"""Exercise the production audit using isolated, intentionally unsound Lean fixtures."""

from pathlib import Path
import json
import shutil
import sys
from tempfile import TemporaryDirectory

import verify


def rejected(call, reason):
    try:
        call()
    except verify.VerificationError as exc:
        if reason not in str(exc):
            raise AssertionError(f'Expected {reason!r}, got {exc}') from exc
        print(f'Rejected as expected: {reason}')
        return
    raise AssertionError(f'Expected rejection for {reason}')


def prebuild_order():
    modules = ['Fixture.First', 'Fixture.Second', 'Fixture.Third']
    assert verify.build_groups(modules, []) == [modules]
    assert verify.build_groups(modules, [modules[2], modules[0]]) == [
        [modules[2]], [modules[0]], modules,
    ]
    rejected(lambda: verify.build_groups(modules, 'Fixture.First'), 'must be a list')
    rejected(lambda: verify.build_groups(modules, ['Fixture.Omitted']), 'Unknown production module')


def refutation_records():
    fields = dict(kind='lemma', location='fixture', assumptions=[], dependencies=[],
                  conditional=False, review='test reviewer', discrepancy=None)
    target = {'name': 'falseClaim', 'module': 'Fixture.Good'}
    proof = {'name': 'refutation', 'module': 'Fixture.Good'}
    refuted = dict(fields, id='printed', statement='False', status='refuted', declarations=[],
                   discrepancy='opposite truth value', refutation={'proposition': target, 'theorem': proof,
                   'corrected_claim': 'corrected', 'erratum': 'ERRATA.md'})
    fixed = dict(fields, id='corrected', statement='True', status='fidelity-reviewed',
                 declarations=[{'name': 'trueClaim', 'module': 'Fixture.Good'}])
    ledger = dict(paper_id='fixture', source_version='fixture v1', inventory_complete=True,
                  coverage_targets={'main_theorems': ['corrected'], 'proof_strategy': ['corrected']},
                  claims=[refuted, fixed])
    verify.ledger_rows(ledger, 'fixture')
    assert verify.status_text(ledger) == 'Done'
    root = Path('portfolio')
    upstream = [
        {'repository': 'https://example.org/first', 'url': 'https://example.org/ref-1'},
        {'repository': 'https://example.org/second', 'url': 'https://example.org/ref-2'},
    ]
    record = dict(id='fixture', title='Fixture', source_url='https://example.org', package='papers/fixture',
                  existing_formalizations=upstream)
    local_only = dict(record, id='local', package='papers/local', existing_formalizations=[])
    external_only = dict(record, id='external', package=None)
    local_ledger = dict(ledger, paper_id='local')
    ledger['coverage_note'] = 'The lower bound assumes a positive level.'
    blocks = verify.coverage_blocks(root, [record, local_only, external_only],
                                    {'fixture': ledger, 'local': local_ledger})
    header, divider, both, local, external = blocks[root / 'README.md'].splitlines()
    assert header == '| Paper | Our formalization | External formalizations | Coverage |'
    assert divider == '| --- | --- | --- | --- |'
    paper, local_link, external_links, coverage = both.strip('| ').split(' | ')
    assert paper == '[Fixture](https://example.org)'
    assert local_link == '[Lean package](papers/fixture/)'
    first, second = external_links.split('<br>')
    assert first.endswith('first (unaudited)](https://example.org/ref-1)')
    assert second.endswith('second (unaudited)](https://example.org/ref-2)')
    assert coverage == 'Done · The lower bound assumes a positive level. [Errata](papers/fixture/ERRATA.md)'
    assert local.strip('| ').split(' | ') == [paper, '[Lean package](papers/local/)', '—', 'Done']
    assert external.strip('| ').split(' | ') == [paper, '—', external_links, 'Queued']
    assert blocks[root / 'papers/fixture/README.md'].endswith(ledger['coverage_note'] + ' [Errata](ERRATA.md)')
    assert blocks[root / 'papers/local/README.md'] == '**Coverage** — Done'
    fixed['conditional'] = True
    rejected(lambda: verify.ledger_rows(ledger, 'fixture'), 'Missing checked correction')
    fixed['conditional'] = False
    refuted['declarations'] = [proof]
    rejected(lambda: verify.ledger_rows(ledger, 'fixture'), 'Incomplete refutation record')


def replay_batches(package):
    modules = [f'Fixture.Batch{idx}' for idx in range(9)]
    for idx, module in enumerate(modules):
        source = f'theorem checkedBatch{idx} : True := trivial\n'
        path = package / 'Fixture' / f'Batch{idx}.lean'
        path.write_text(source, encoding='utf-8')
    verify.run(['lake', 'build', *('+' + module for module in modules)], package)
    verify.replay_modules(package, modules)
    # The first eight pass before the missing target is requested in the next process.
    rejected(lambda: verify.replay_modules(package, modules[:8] + ['Fixture.Absent']), 'Fixture.Absent')
    # Replay accepts axiom declarations. The separate all-local audit must reject
    # an unlisted axiom in the final module even when no ledger row mentions it.
    source = package / 'Fixture' / 'Batch8.lean'
    source.write_text('axiom badBatchAxiom : False\ntheorem unlistedBatch8 : False := badBatchAxiom\n',
                      encoding='utf-8')
    verify.run(['lake', 'build', '+' + modules[-1]], package)
    rejected(lambda: verify.audit(package, modules, []), 'forbidden axiom badBatchAxiom')


def public_checkout():
    """The release must verify without a maintainer's private catalogue or planning notes."""
    with TemporaryDirectory() as directory:
        root = Path(directory)
        key = 'arxiv-2407-14084'
        package = root / 'papers' / key
        package.mkdir(parents=True)
        paper = dict(id=key, title='Example', source_url='https://arxiv.org/abs/2407.14084v1',
                     package='papers/' + key, existing_formalizations=[])
        queued = dict(id='queued', title='A journal paper', source_url='https://doi.org/10.1000/example',
                      package=None, existing_formalizations=[])
        ledger = verify.read_json(verify.ROOT / 'papers' / key / 'coverage.json')
        (package / 'coverage.json').write_text(json.dumps(ledger), encoding='utf-8')
        for row in ledger['claims']:
            if row.get('refutation'):
                (package / row['refutation']['erratum']).write_text('Correction', encoding='utf-8')
        expected = verify.coverage_blocks(root, [paper, queued], {key: ledger})
        for path, block in expected.items():
            path.write_text(f'{verify.BEGIN}\n\n{block}\n\n{verify.END}\n', encoding='utf-8')
        records, ledgers = verify.load_portfolio(root)
        verify.sync_blocks(verify.coverage_blocks(root, records, ledgers))
        readme = root / 'README.md'
        table = readme.read_text(encoding='utf-8')
        readme.write_text(table.replace('14084v1)', '14084v2)'), encoding='utf-8')
        rejected(lambda: verify.load_portfolio(root), 'Mismatched public source version')
        readme.write_text(table.replace('[Lean package](papers/' + key + '/)', '—'), encoding='utf-8')
        rejected(lambda: verify.load_portfolio(root), 'Catalogue/package mismatch')


def fixtures(pin):
    with TemporaryDirectory() as directory:
        package = Path(directory)
        (package / 'lean-toolchain').write_text(pin, encoding='utf-8')
        (package / 'lakefile.toml').write_text('name = "fixtures"\n[[lean_lib]]\nname = "Fixture"\n')
        cases = [
            ('Good', 'def aStatement : Prop := True\ndef falseClaim : Prop := False\n'
             'theorem refutation : ¬falseClaim := id\ntheorem trueClaim : True := trivial\n'
             'theorem good (p q : Prop) (h : p ↔ q) : p = q := propext h', 'good', None),
            ('Hole', 'theorem hole : True := by sorry', 'hole', 'forbidden axiom sorryAx'),
            ('Indirect', 'axiom unsupported : False\ntheorem middle : False := unsupported\n'
             'theorem indirect : True := middle.elim', 'indirect', 'indirect uses forbidden axiom unsupported'),
        ]
        for prefix, source, name, error in cases:
            # Unique modules keep previous results out of the import closure of each new case.
            module = 'Fixture.' + prefix
            (package / 'Fixture').mkdir(exist_ok=True)
            (package / 'Fixture' / (prefix + '.lean')).write_text(source + '\n', encoding='utf-8')
            verify.run(['lake', 'build', '+' + module], package)
            def check():
                return verify.audit(package, [module], [(name, module)])
            if error:
                rejected(check, error)
            else:
                print(check())
                rejected(lambda: verify.audit(package, [module], [('missing', module)]), 'Missing declaration')
                rejected(lambda: verify.audit(package, [module], [('True.intro', module)]),
                         'Missing declaration True.intro in Fixture.Good')
                rejected(lambda: verify.audit(package, [module], [('aStatement', module)],
                                              theorems={'aStatement'}), 'Expected theorem aStatement')
                verify.audit(package, [module], [('refutation', module), ('falseClaim', module)],
                             theorems={'refutation'}, refutations=[('falseClaim', 'refutation')])
                rejected(lambda: verify.audit(package, [module], [('trueClaim', module), ('falseClaim', module)],
                                              theorems={'trueClaim'}, refutations=[('falseClaim', 'trueClaim')]),
                         'Type mismatch')
                refutation_records()
        replay_batches(package)
        path = package / 'README.md'
        path.write_text(verify.BEGIN + '\nUnsubstantiated completion claim\n' + verify.END)
        rejected(lambda: verify.sync_blocks({path: '0/1 checked'}), 'Stale status')
        verify.sync_blocks({path: '0/1 checked'}, write=True)
        verify.sync_blocks({path: '0/1 checked'})
        (package / 'catalogue.json').write_text('{"papers": []}')
        (package / 'papers' / 'omitted').mkdir(parents=True)
        rejected(lambda: verify.load_portfolio(package), 'Catalogue/package mismatch')
        (package / 'papers' / 'omitted').rmdir()
        (package / 'scripts').mkdir()
        shutil.copyfile(verify.__file__, package / 'scripts' / 'verify.py')
        rejected(lambda: verify.run([sys.executable, 'scripts/verify.py'], package), 'No verified mathematics')
        main = {'id': 'main', 'conditional': True, 'status': 'fidelity-reviewed'}
        route = {'id': 'route', 'conditional': False, 'status': 'unstarted'}
        source = {'claims': [main, route], 'coverage_targets': {
            'main_theorems': ['main'], 'proof_strategy': ['main', 'route']}}
        assert verify.status_text(source) == verify.status_text() == 'Queued'
        main['conditional'] = False
        assert verify.status_text(source) == 'Queued'
        route['status'] = 'fidelity-reviewed'
        assert verify.status_text(source) == 'Done'
        print('Done requires both the main theorem and the source proof strategy.')


if __name__ == '__main__':
    prebuild_order()
    public_checkout()
    papers = sys.argv[1:] or verify.load_portfolio(verify.ROOT)[1]
    pins = {(verify.ROOT / 'papers' / key / 'lean-toolchain').read_text(encoding='utf-8').strip()
            for key in papers}
    if not pins:
        sys.exit('No active toolchain pins to test')
    for toolchain in sorted(pins):
        print(f'Testing {toolchain}', flush=True)
        fixtures(toolchain)
