"""Build the packages and audit the declarations recorded in their coverage ledgers."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
CHECKED = {"proof-checked", "fidelity-reviewed"}
STATUSES = CHECKED | {"unstarted", "statement-only", "proof-in-progress", "blocked"}
OPEN = {"conjecture", "open-question"}
KINDS = OPEN | {"definition", "theorem", "lemma", "proposition", "corollary", "construction",
                "example", "counterexample", "claim", "other", "helper"}
THEOREM_KINDS = {'theorem', 'lemma', 'proposition', 'corollary'}
BEGIN, END = "<!-- coverage:start -->", "<!-- coverage:end -->"


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def run(cmd, cwd, *, stdin=None):
    result = subprocess.run(cmd, cwd=cwd, input=stdin, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    require(result.returncode == 0, f"{' '.join(cmd)} in {cwd} failed\n{result.stdout}")
    return result.stdout.strip()


def modules_in(package):
    modules = set()
    for base, dirs, files in os.walk(package):
        dirs[:] = [d for d in dirs if not d.startswith('.') and d != 'drafts']
        for filename in files:
            path = (Path(base) / filename).relative_to(package)
            if path.suffix != '.lean' or path == Path('lakefile.lean'):
                continue
            module = '.'.join(path.with_suffix('').parts)
            require(lean_name(module), f"Unsupported module name: {path}")
            modules.add(module)
    return sorted(modules)


def lean_name(name):
    # Validate identifiers interpolated into the generated audit command. Supports Unicode letters.
    return isinstance(name, str) and all(re.fullmatch(r"[^\W\d][\w'?!]*", part)
                                         for part in name.split('.'))


def ledger_rows(ledger, paper_id):
    require(ledger['paper_id'] == paper_id, f"Wrong paper in ledger for {paper_id}")
    require(isinstance(ledger['inventory_complete'], bool) and ledger['source_version'],
            f"Missing ledger scope for {paper_id}")
    ids = set()
    for row in ledger['claims']:
        key = row['id']
        require(isinstance(key, str) and key and key not in ids, f"Duplicate or empty row {key}")
        ids.add(key)
        require(row['kind'] in KINDS and row['status'] in STATUSES, f"Invalid classification: {key}")
        require(row['location'] and row['statement'] and 'assumptions' in row
                and 'review' in row and 'discrepancy' in row, f"Missing claim evidence: {key}")
        require(isinstance(row['dependencies'], list) and isinstance(row['conditional'], bool)
                and isinstance(row['declarations'], list), f"Invalid claim metadata: {key}")
        if row['status'] in CHECKED:
            require(row['declarations'] and row['kind'] not in OPEN, f"No proved result: {key}")
        if row['status'] == 'fidelity-reviewed':
            require(row['review'] and str(row['review']).lower() not in {'pending', 'unreviewed', 'none'},
                    f"Missing fidelity reviewer: {key}")
        for decl in row['declarations']:
            require(lean_name(decl['name']) and lean_name(decl['module']), f"Invalid declaration: {key}")
    for row in ledger['claims']:
        for dep in row['dependencies']:
            require(dep in ids and dep != row['id'], f"Invalid dependency {dep} for {row['id']}")
    return ledger['claims']


def load_portfolio(root):
    records = read_json(root / 'catalogue.json')['papers']
    ledgers = {}
    ids = set()
    for record in records:
        key = record['id']
        require(re.fullmatch(r'[a-z0-9][a-z0-9-]*', key) and key not in ids, f"Invalid paper ID {key}")
        ids.add(key)
        if record.get('package') is None:
            continue
        require(record['package'] == 'papers/' + key, f"Wrong package path for {key}")
        ledger = read_json(root / record['package'] / 'coverage.json')
        ledger_rows(ledger, key)
        snapshot = record['source_snapshot']
        require(record['formalization_target'] == ledger['source_version'] == snapshot['version'],
                f'Mismatched source version for {key}')
        require(ledger['source_url'] == snapshot['url'] and ledger.get('sha256') == snapshot.get('sha256'),
                f'Mismatched source URL or checksum for {key}')
        ledgers[key] = ledger
    dirs = {path.name for path in (root / 'papers').iterdir() if path.is_dir() and not path.name.startswith('.')}
    require(dirs == set(ledgers), f"Catalogue/package mismatch: {sorted(dirs ^ set(ledgers))}")
    return records, ledgers


def covered(row):
    return row['status'] in CHECKED and not row['conditional']


def obligations(ledger):
    return [r for r in ledger['claims'] if r['kind'] not in OPEN | {'helper'}]


def status_text(ledger):
    rows = obligations(ledger)
    checked = sum(covered(r) for r in rows)
    reviewed = sum(covered(r) and r['status'] == 'fidelity-reviewed' for r in rows)
    scope = 'full claim inventory' if ledger['inventory_complete'] else 'claim inventory in progress'
    return f'{checked}/{len(rows)} listed obligations checked, {reviewed} fidelity-reviewed. {scope.capitalize()}'


def coverage_blocks(root, records, ledgers):
    table = ['| Paper | Formalization | Coverage |', '| --- | --- | --- |']
    blocks = {}
    for paper in records:
        key, title = paper['id'], paper['title'].replace('|', r'\|')
        source = f"[{title}]({paper['source_url']})"
        links = []
        for upstream in paper.get('existing_formalizations', []):
            label = upstream['repository'].rstrip('/').split('/')[-1]
            links.append(f"[External {label} (unaudited)]({upstream['url']})")
        if key not in ledgers:
            table.append(f"| {source} | {' · '.join(links) or '—'} | Queued |")
            continue
        ledger, package = ledgers[key], paper['package']
        summary = status_text(ledger)
        remaining = [r['id'] for r in obligations(ledger) if not covered(r)]
        pending = ('Outstanding listed obligations include ' + ', '.join(f'`{key}`' for key in remaining)
                   if remaining else 'All currently listed obligations are checked')
        blocks[root / package / 'README.md'] = summary + '.\n\n' + pending + '. See [the ledger](coverage.json).'
        links.insert(0, f'[Lean package]({package}/)')
        table.append(f"| {source} | {' · '.join(links)} | {summary} |")
    blocks[root / 'README.md'] = '\n'.join(table)
    return blocks


def sync_blocks(blocks, write=False):
    for path, block in blocks.items():
        old = path.read_text(encoding='utf-8')
        require(old.count(BEGIN) == old.count(END) == 1 and old.index(BEGIN) < old.index(END),
                f'Missing or duplicated coverage markers in {path}')
        new = old.split(BEGIN)[0] + BEGIN + '\n\n' + block + '\n\n' + END + old.split(END)[1]
        if old != new:
            require(write, f'Stale status in {path}. Run python scripts/verify.py --update-status.')
            path.write_text(new, encoding='utf-8')


def check_lock(package, manifest):
    for dep in manifest['packages']:
        rev = dep.get('rev', '')
        require(dep['type'] == 'git' and re.fullmatch('[0-9a-f]{40}', rev),
                f"Dependency lacks an exact Git revision: {dep['name']}")
        checkout = package / manifest['packagesDir'] / dep['name']
        require(run(['git', 'rev-parse', 'HEAD'], checkout) == rev, f"Wrong revision for {dep['name']}")
        require(not run(['git', 'status', '--porcelain'], checkout), f"Dirty dependency {dep['name']}")


def get_mathlib_cache(package, modules, manifest):
    if not any(dep['name'] == 'mathlib' for dep in manifest['packages']):
        return
    # This set only narrows cache downloads. Lake builds every actual import independently.
    imports = set()
    pattern = r'^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(Mathlib(?:\.[\w\']+)*)\b'
    for module in modules:
        path = package / Path(*module.split('.')).with_suffix('.lean')
        imports.update(re.findall(pattern, path.read_text(encoding='utf-8'), re.MULTILINE))
    build = package / manifest['packagesDir'] / 'mathlib' / '.lake' / 'build' / 'lib' / 'lean'
    missing = [m for m in sorted(imports) if not (build / Path(*m.split('.')).with_suffix('.olean')).is_file()]
    if missing:
        print(run(['lake', 'exe', 'cache', 'get', *missing], package))


def audit(package, modules, decls, inspect=False, theorems=()):
    """Check projected axioms on the compiled environment, including unlisted local helpers."""
    imports = ['import Lean', *(f'import {module}' for module in modules)]
    declared = ', '.join(f'(`{d[0]}, `{d[1]})' for d in decls)
    theorem_names = ', '.join('`' + name for name in sorted(theorems))
    mod_names = ', '.join('`' + m for m in modules)
    commands = imports + [f'''open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for mod in env.allImportedModuleNames do
    if (`drafts).isPrefixOf mod then throwError m!"Production imports draft module {{mod}}"
  for name in ([{theorem_names}] : List Name) do
    unless env.find? name matches some (.thmInfo _) do throwError m!"Expected theorem {{name}}"
  let declarations : List (Name × Name) := [{declared}]
  for (name, mod) in declarations do
    unless env.contains name && (env.getModuleIdxFor? name == env.getModuleIdx? mod) do
      throwError m!"Missing declaration {{name}} in {{mod}}"
    let axioms ← collectAxioms name
    logInfo m!"{{name}}: {{axioms}}"
    for ax in axioms do
      unless allowed.contains ax do throwError m!"{{name}} uses forbidden axiom {{ax}}"
  for mod in ([{mod_names}] : List Name) do
    let some idx := env.getModuleIdx? mod | throwError m!"Missing module {{mod}}"
    for name in env.header.moduleData[idx]!.constNames do
      for ax in (← collectAxioms name) do
        unless allowed.contains ax do throwError m!"{{name}} uses forbidden axiom {{ax}}"''']
    if inspect:
        commands += ['set_option pp.universes true', 'set_option pp.explicit true']
        names = ', '.join('`' + d[0] for d in decls)
        commands.append(f'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in ([{names}] : List Name) do
    let id := mkIdent name
    if env.find? name matches some (.thmInfo _) then
      elabCommand (← `(command| #print sig $id))
    else
      elabCommand (← `(command| #print $id))''')
    return run(['lake', 'env', 'lean', '--stdin'], package, stdin='\n'.join(commands) + '\n')


def verify_package(package, ledger, inspect=False, fetch_cache=False):
    pin = (package / 'lean-toolchain').read_text(encoding='utf-8').strip()
    match = re.fullmatch(r'leanprover/lean4:v(\d+\.\d+\.\d+(?:-rc\d+)?)', pin)
    require(match, f'Expected an exact Lean release or release-candidate pin in {package}')
    manifest_path = package / 'lake-manifest.json'
    lock = manifest_path.read_bytes()
    manifest = json.loads(lock)
    version = run(['lake', 'env', 'lean', '--version'], package)
    require(re.search(r'\bversion ' + re.escape(match[1]) + r'(?=[, )]|$)', version),
            f'Toolchain mismatch: expected {pin}, got {version}')
    modules = modules_in(package)
    require(modules, f'No production modules in {package}')
    if fetch_cache:
        get_mathlib_cache(package, modules, manifest)
    decls = set()
    theorems = set()
    for row in ledger['claims']:
        for decl in row['declarations']:
            if decl['module'].split('.')[0] == 'drafts' and row['status'] not in CHECKED:
                require((package / Path(*decl['module'].split('.')).with_suffix('.lean')).is_file(),
                        f"Missing draft file for {row['id']}")
                continue
            require(decl['module'] in modules, f"Missing module {decl['module']} for {row['id']}")
            decls.add((decl['name'], decl['module']))
            if row['kind'] in THEOREM_KINDS and row['status'] in CHECKED:
                theorems.add(decl['name'])
    print(run(['lake', 'build', *('+' + module for module in modules)], package))
    require(manifest_path.read_bytes() == lock, 'Lake changed the pinned manifest during the build')
    check_lock(package, manifest)
    print(audit(package, modules, sorted(decls), inspect, theorems))
    # leanchecker replays every imported module matching a prefix. Avoid rescanning Mathlib for each file.
    roots = [m for m in modules if not any(m.startswith(other + '.') for other in modules)]
    replay = run(['lake', 'env', 'leanchecker', '--verbose', *roots], package)
    replayed = {line.removeprefix('replaying ') for line in replay.splitlines() if line.startswith('replaying ')}
    require(set(modules) <= replayed, f'Kernel replay omitted modules: {sorted(set(modules) - replayed)}')
    print(replay)
    print(f'{package.name}: {status_text(ledger)}. Built {", ".join(modules)} with {version}.')
    return sum(r['status'] in CHECKED and r['kind'] not in OPEN | {'definition', 'helper'}
               for r in ledger['claims'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paper', nargs='?', help='catalogue ID (default: all active packages)')
    parser.add_argument('--inspect', action='store_true', help='print elaborated declarations and bodies')
    parser.add_argument('--fetch-cache', action='store_true', help='fetch official cache for imported Mathlib modules')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--update-status', action='store_true', help='build all, then refresh coverage blocks')
    group.add_argument('--status-only', action='store_true', help='check bookkeeping only, without a build')
    args = parser.parse_args()
    records, ledgers = load_portfolio(ROOT)
    blocks = coverage_blocks(ROOT, records, ledgers)
    require(not args.paper or args.paper in ledgers, f'No active package for {args.paper}')
    require(not (args.update_status and args.paper), '--update-status verifies the entire portfolio')
    if args.status_only:
        sync_blocks(blocks)
        print('Coverage bookkeeping agrees. No Lean build or proof audit requested.')
        return
    selected = [args.paper] if args.paper else ledgers
    checked = sum(verify_package(ROOT / 'papers' / key, ledgers[key], args.inspect, args.fetch_cache)
                  for key in selected)
    require(checked > 0, 'No verified mathematics in the selected packages')
    sync_blocks(blocks, args.update_status)


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError) as exc:
        sys.exit(str(exc))
