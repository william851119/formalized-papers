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
STATUSES = CHECKED | {"unstarted", "statement-only", "proof-in-progress", "blocked", "refuted"}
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


def build_groups(modules, prebuild):
    """Build memory-intensive module families sequentially before the full package."""
    require(isinstance(prebuild, list), 'prebuild_modules must be a list of local module names')
    for module in prebuild:
        require(isinstance(module, str) and module in modules,
                f'Unknown production module in prebuild_modules: {module!r}')
    return [[module] for module in prebuild] + [modules]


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
        if row['status'] in {'fidelity-reviewed', 'refuted'}:
            require(row['review'] and str(row['review']).lower() not in {'pending', 'unreviewed', 'none'},
                    f"Missing fidelity reviewer: {key}")
        for decl in row['declarations']:
            require(lean_name(decl['name']) and lean_name(decl['module']), f"Invalid declaration: {key}")
    by_id = {r['id']: r for r in ledger['claims']}
    targets = ledger.get('coverage_targets')
    require(isinstance(targets, dict) and set(targets) == {'main_theorems', 'proof_strategy'},
            f"Missing main theorem or proof strategy targets for {paper_id}")
    for category, names in targets.items():
        require(isinstance(names, list) and names and
                all(isinstance(name, str) and name in ids for name in names),
                f"Invalid {category} targets for {paper_id}")
        require(all(by_id[name]['kind'] not in OPEN for name in names),
                f"Open question used as a coverage target for {paper_id}")
    require(all(by_id[name]['kind'] in THEOREM_KINDS for name in targets['main_theorems']),
            f"Expected a theorem or lemma as a main result for {paper_id}")
    for row in ledger['claims']:
        for dep in row['dependencies']:
            require(dep in ids and dep != row['id'], f"Invalid dependency {dep} for {row['id']}")
        if row['status'] != 'refuted':
            require('refutation' not in row, f"Refutation attached to {row['status']} row {row['id']}")
            continue
        ref = row.get('refutation')
        require(isinstance(ref, dict) and not row['conditional'] and not row['declarations']
                and row['discrepancy'] and row['kind'] not in OPEN | {'helper'},
                f"Incomplete refutation record for {row['id']}")
        for field in ('proposition', 'theorem'):
            decl = ref.get(field, {})
            require(lean_name(decl.get('name')) and lean_name(decl.get('module')),
                    f"Missing refutation {field} for {row['id']}")
        corrected = by_id.get(ref.get('corrected_claim'))
        require(corrected and corrected['status'] == 'fidelity-reviewed' and not corrected['conditional']
                and corrected['kind'] not in OPEN | {'helper'}, f"Missing checked correction for {row['id']}")
        require(re.fullmatch(r'[A-Za-z0-9_-]+\.md', ref.get('erratum', '')),
                f"Expected an erratum file for {row['id']}")
    return ledger['claims']


def records_from_readme(root):
    """Read the public bibliography; package ledgers are the source for proof coverage."""
    doc = (root / 'README.md').read_text(encoding='utf-8')
    require(doc.count(BEGIN) == doc.count(END) == 1 and doc.index(BEGIN) < doc.index(END),
            'Missing or duplicated collection table')
    lines = doc.split(BEGIN)[1].split(END)[0].strip().splitlines()
    require(len(lines) >= 2 and lines[0] == '| Paper | Our formalization | External formalizations | Coverage |'
            and lines[1] == '| --- | --- | --- | --- |', 'Invalid collection table headers')
    records = []
    seen_urls = set()
    for line in lines[2:]:
        cells = re.split(r'(?<!\\)\|', line)
        require(len(cells) == 6 and cells[0] == cells[-1] == '', f'Invalid collection row: {line}')
        source, local, external, _ = (cell.strip() for cell in cells[1:-1])
        article = re.fullmatch(r'\[(.+)\]\((https://[^\s)]+)\)', source)
        require(article and article[2] not in seen_urls, f'Invalid or repeated paper link: {source}')
        seen_urls.add(article[2])
        package = re.fullmatch(r'\[Lean package\]\(papers/([a-z0-9][a-z0-9-]*)/\)', local)
        require(local == '—' or package, f'Invalid Lean package link: {local}')
        arxiv = re.fullmatch(r'https://arxiv\.org/abs/(\d{4}\.\d{4,5})(v\d+)', article[2])
        if arxiv:
            key = 'arxiv-' + arxiv[1].replace('.', '-')
            require(not package or package[1] == key, f'Package does not match arXiv ID: {source}')
        else:
            key = package[1] if package else 'journal-' + re.sub('[^a-z0-9]+', '-', article[2].lower()).strip('-')
        records.append(dict(id=key, title=article[1].replace(r'\|', '|'), source_url=article[2],
                            package=('papers/' + key if package else None), external_cell=external))
    return records


def load_portfolio(root):
    catalogue = root / 'catalogue.json'
    records = read_json(catalogue)['papers'] if catalogue.exists() else records_from_readme(root)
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
        for row in ledger['claims']:
            if row['status'] == 'refuted':
                erratum = root / record['package'] / row['refutation']['erratum']
                require(erratum.is_file() and erratum.read_text(encoding='utf-8').strip(), f'Missing erratum: {erratum}')
        if catalogue.exists():
            snapshot = record['source_snapshot']
            require(record['formalization_target'] == ledger['source_version'] == snapshot['version'],
                    f'Mismatched source version for {key}')
            require(ledger['source_url'] == snapshot['url'] and ledger.get('sha256') == snapshot.get('sha256'),
                    f'Mismatched source URL or checksum for {key}')
        else:
            require(re.fullmatch('[0-9a-f]{64}', ledger.get('sha256', '')) and
                    ledger.get('source_url', '').startswith('https://'), f'Invalid source record for {key}')
            if key.startswith('arxiv-'):
                version = record['source_url'].rsplit('/', 1)[-1]
                require(ledger['source_version'] == 'arXiv:' + version and
                        ledger['source_url'] == 'https://arxiv.org/pdf/' + version,
                        f'Mismatched public source version for {key}')
        ledgers[key] = ledger
    dirs = {path.name for path in (root / 'papers').iterdir() if path.is_dir() and not path.name.startswith('.')}
    require(dirs == set(ledgers), f"Catalogue/package mismatch: {sorted(dirs ^ set(ledgers))}")
    return records, ledgers


def status_text(ledger=None):
    if ledger is None:
        return 'Queued'
    reviewed = {row['id'] for row in ledger['claims']
                if row['status'] == 'fidelity-reviewed' and not row['conditional']}
    targets = ledger['coverage_targets']
    return 'Done' if reviewed.issuperset(targets['main_theorems'] + targets['proof_strategy']) else 'Queued'


def coverage_blocks(root, records, ledgers):
    table = ['| Paper | Our formalization | External formalizations | Coverage |', '| --- | --- | --- | --- |']
    blocks = {}
    for paper in records:
        key, title = paper['id'], paper['title'].replace('|', r'\|')
        source = f"[{title}]({paper['source_url']})"
        local_link = '—'
        external_links = []
        for upstream in paper.get('existing_formalizations', []):
            label = upstream['repository'].rstrip('/').split('/')[-1]
            external_links.append(f"[{label} (unaudited)]({upstream['url']})")
        summary = status_text(ledgers.get(key))
        if key in ledgers:
            package = paper['package']
            note = ledgers[key].get('coverage_note')
            package_summary = summary
            if note:
                annotated = f'{summary} · {note}'
                package_summary = annotated + ' [Errata](ERRATA.md)'
                summary = annotated + f' [Errata]({package}/ERRATA.md)'
            blocks[root / package / 'README.md'] = '**Coverage** — ' + package_summary
            local_link = f'[Lean package]({package}/)'
        external = paper.get('external_cell', '<br>'.join(external_links) or '—')
        table.append(f"| {source} | {local_link} | {external} | {summary} |")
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
    pattern = r"^(?:(?:public|meta) +)*import +(?:all +)?([\w'.]+)"
    deps = [package / manifest['packagesDir'] / d['name'] / (d.get('subDir') or '')
            for d in manifest['packages'] if d['name'] != 'mathlib']
    pending = [package / Path(*m.split('.')).with_suffix('.lean') for m in modules]
    visited = set(modules)
    while pending:
        path = pending.pop()
        for module in re.findall(pattern, path.read_text(encoding='utf-8'), re.MULTILINE):
            if module in visited:
                continue
            visited.add(module)
            if module.split('.')[0] == 'Mathlib':
                imports.add(module)
                continue
            relative = Path(*module.split('.')).with_suffix('.lean')
            source = next((d / relative for d in deps if (d / relative).is_file()), None)
            if source:
                pending.append(source)
    build = package / manifest['packagesDir'] / 'mathlib' / '.lake' / 'build' / 'lib' / 'lean'
    missing = [m for m in sorted(imports) if not (build / Path(*m.split('.')).with_suffix('.olean')).is_file()]
    if missing:
        print(run(['lake', 'exe', 'cache', 'get', *missing], package))


def audit(package, modules, decls, inspect=False, theorems=(), refutations=()):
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
    for target, theorem in refutations:
        # Lean checks both the recorded proposition and the exact type of its negative certificate.
        commands.extend([f'#check ({target} : Prop)', f'example : ¬ {target} := {theorem}'])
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


def replay_modules(package, modules):
    # replayFromImports frees its imported environment. Restart Lean periodically to
    # release the target .olean regions retained by the pinned LeanChecker versions.
    for start in range(0, len(modules), 8):
        batch = modules[start:start + 8]
        script = ['import LeanChecker']
        for module in batch:
            script.extend(['#eval show IO Unit from do', f'  replayFromImports `{module}',
                           f'  IO.println "replaying {module}"'])
        replay = run(['lake', 'env', 'lean', '--stdin'], package, stdin='\n'.join(script) + '\n')
        replayed = {line.removeprefix('replaying ') for line in replay.splitlines()
                    if line.startswith('replaying ')}
        missing = set(batch) - replayed
        require(not missing, f'Kernel replay omitted modules: {sorted(missing)}')
        print(replay, flush=True)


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
    refutations = []
    for row in ledger['claims']:
        entries = row['declarations']
        if row['status'] == 'refuted':
            ref = row['refutation']
            entries = [ref['proposition'], ref['theorem']]
            refutations.append((ref['proposition']['name'], ref['theorem']['name']))
            theorems.add(ref['theorem']['name'])
        for decl in entries:
            if decl['module'].split('.')[0] == 'drafts' and row['status'] not in CHECKED | {'refuted'}:
                require((package / Path(*decl['module'].split('.')).with_suffix('.lean')).is_file(),
                        f"Missing draft file for {row['id']}")
                continue
            require(decl['module'] in modules, f"Missing module {decl['module']} for {row['id']}")
            decls.add((decl['name'], decl['module']))
            if row['kind'] in THEOREM_KINDS and row['status'] in CHECKED:
                theorems.add(decl['name'])
    for group in build_groups(modules, ledger.get('prebuild_modules', [])):
        print(run(['lake', 'build', *('+' + module for module in group)], package))
    require(manifest_path.read_bytes() == lock, 'Lake changed the pinned manifest during the build')
    check_lock(package, manifest)
    print(audit(package, modules, sorted(decls), inspect, theorems, refutations))
    replay_modules(package, modules)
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
