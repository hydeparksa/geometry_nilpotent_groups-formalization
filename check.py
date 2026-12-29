"""Build, compare the manuscript snapshot, and audit the compiled project."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys

paper_url = 'https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper'
papers = Path(os.environ['QI_PAPERS']).resolve() if 'QI_PAPERS' in os.environ else None
# These are the two general assertions of §3. The classification and
# marked results use the direct time estimate in EstimateEnergy instead.
conditional_labels = {'PaperI.le:heat', 'PaperI.co:time'}
reports = [('PaperI', 'AUDIT-PAPER-I.md'), ('PaperII', 'AUDIT-PAPER-II.md')]
theorem_link = re.compile(r'\[`(QINilpotent\.[^`]+)`\]\((QINilpotent/[^)#]+\.lean)(?:#L(\d+))?\)')


def module_name(file):
    return '.'.join(Path(file).with_suffix('').parts)


def check_statements(theorems, heat):
    """Match the two audit tables to the frozen labels and compiled theorems.

    This checks the references. The interpretation of the assertions, including
    qualifications in individual rows, remains a mathematical judgement.
    """
    snapshot = json.loads(Path('inventory.json').read_text())
    frozen = snapshot['statements']
    row = re.compile(r'^\| `(PaperII?\.[^`]+)` \| ([^|]*) \| ([^|]+) \|')
    heat_names = {name for _, name in heat}
    for paper, report in reports:
        inventory = {key for key in frozen if key.startswith(paper + '.')}
        seen = set()
        targets = 0
        for line in Path(report).read_text().splitlines():
            match = row.match(line)
            if not match:
                continue
            key, status, refs = match.groups()
            if key not in inventory or key in seen:
                sys.exit(f'Unknown or repeated label {key} in {report}')
            seen.add(key)
            part = frozen[key][0]
            file = part + '.tex'
            number = snapshot['lines'][key]
            if not line.endswith(f'| [{Path(file).name} L{number}]({paper_url}/{file}#L{number}) |'):
                sys.exit(f'Incorrect TeX location for {key} in {report}')
            links = theorem_link.findall(refs)
            if not status.strip() or not links or theorem_link.sub('', refs).strip(' ,'):
                sys.exit(f'Incomplete statement row for {key} in {report}')
            expected = 'Verified'
            if key in {'PaperII.prin:liouville', 'PaperII.prin:highest', 'PaperII.prin:parallel'}:
                expected = 'Derived'
            elif key == 'PaperII.prin:gauss':
                expected = 'Applications'
            conditional = any(name in heat_names for name, _, _ in links)
            if conditional != (key in conditional_labels):
                sys.exit(f'Unexpected heat dependence or missing conditional result for {key}')
            if conditional:
                expected = 'Verified (FR)'
            if status.strip() != expected:
                sys.exit(f'Incorrect audit status for {key} in {report}, expected {expected}')
            for name, file, location in links:
                mod = module_name(file)
                if (mod, name) not in theorems:
                    sys.exit(f'{key} refers to {name}, not a public theorem in {mod}')
                if not location:
                    sys.exit(f'Missing source line for {name} in {file}')
                lines = Path(file).read_text().splitlines()
                n = int(location)
                short = re.escape(name.rsplit('.', 1)[-1])
                declaration = rf'\b(?:theorem|lemma)\b.*\b{short}(?=\W|$)'
                if not 1 <= n <= len(lines) or not re.search(declaration, lines[n - 1]):
                    sys.exit(f'Stale location for {name} in {file} at line {n}')
                targets += 1
        if inventory != seen:
            sys.exit(f'Missing labels in {report} {sorted(inventory - seen)}')
        print(f'{paper} audit covers {len(seen)} labels with {targets} checked theorem links.')


def check_revisions():
    """Reconcile the TeX revision guide with the individual manuscript notes."""
    notes = Path('REPAIRS.md').read_text()
    guide = Path('TEX-EDITS.md').read_text()
    anchors = re.findall(r'^<a id="([^"]+)"></a>\n\n#{2,3} ', notes, re.M)
    headings = re.findall(r'^#{2,3} (?!Guide to the notes$)', notes, re.M)
    if len(anchors) != len(headings) or len(anchors) != len(set(anchors)):
        sys.exit('A manuscript note has a missing or repeated anchor')
    statement_patch = Path('revisions/statements.patch').read_text()
    excerpts = re.findall(r'^~~~diff\n(.*?)^~~~$', guide, re.S | re.M)
    if excerpts != [statement_patch]:
        sys.exit('The two proposed statement changes disagree with the guide')
    hunks = {}
    for file in sorted(Path('revisions').glob('*.patch')):
        source = None
        for i, line in enumerate(file.read_text().splitlines(), 1):
            if line.startswith('--- a/final-paper/'):
                source = paper_url + '/' + line[len('--- a/final-paper/'):]
            if line.startswith('@@ '):
                hunks[f'{file}#L{i}'] = source
    indexed = []
    targets = []
    tex = {f'{paper_url}/{name}.tex' for name in
           json.loads(Path('inventory.json').read_text())['files']}
    for row in guide.splitlines():
        if not row.startswith('| ') or '](REPAIRS.md#' not in row:
            continue
        links = re.findall(r'\]\((revisions/[^)#]+\.patch#L\d+)\)', row)
        action = row.split('|')[3].strip().partition(' ')[0]
        if action not in {'Correct', 'Clarify', 'Option', 'Background', 'Linked'}:
            sys.exit(f'Unknown revision category in {row}')
        if bool(links) != (action in {'Correct', 'Clarify'}):
            sys.exit(f'Missing or unexpected proposed edit in {row}')
        for link in links:
            if (action == 'Correct') != link.startswith('revisions/statements.patch#'):
                sys.exit(f'Misclassified statement change in {row}')
        indexed.extend(links)
        targets += re.findall(r'\]\(REPAIRS.md#([^)]+)\)', row)
        sources = re.findall(r'\]\(([^)#]+\.tex)#L(\d+)\)', row)
        if not sources:
            sys.exit(f'Missing TeX source in {row}')
        for link in links:
            if hunks.get(link) not in {file for file, _ in sources}:
                sys.exit(f'Proposed passage does not match the TeX source in {row}')
        for file, line in sources:
            if file not in tex:
                sys.exit(f'Unknown TeX file in {row}')
            if papers is None:
                continue
            lines = (papers / file[len(paper_url)+1:]).read_text().splitlines()
            if not 1 <= int(line) <= len(lines) or not lines[int(line)-1].strip():
                sys.exit(f'Stale TeX source in {row}')
    if targets != anchors:
        sys.exit('TEX-EDITS.md must list each note in REPAIRS.md once, in order')
    for anchor in re.findall(r'\]\(REPAIRS.md#([^)]+)\)', guide):
        if anchor not in anchors:
            sys.exit(f'Unknown manuscript note {anchor}')
    if not hunks or sorted(indexed) != sorted(hunks):
        sys.exit('Index each proposed TeX passage exactly once in TEX-EDITS.md')
    print(f'Verified {len(targets)} manuscript notes and {len(hunks)} proposed TeX passages.')


def check_heat_register(heat):
    """Match the external theorem index to the compiled theorem types."""
    rows = re.compile(r'^\| \[([^\]]+)\]\((QINilpotent/PaperI/[^)]+\.lean)\) \| ([^|]+) \|$')
    registered = []
    seen = set()
    for line in Path('EXTERNAL_RESULTS.md').read_text().splitlines():
        match = rows.match(line)
        if match:
            title, path, names = match.groups()
            if path != f'QINilpotent/PaperI/{title}.lean' or path in seen:
                sys.exit(f'Incorrect or repeated external theorem link for {title}')
            seen.add(path)
            if not re.fullmatch(r'`[^`]+`(?:, `[^`]+`)*', names):
                sys.exit(f'Incomplete external theorem list for {title}')
            for name in re.findall(r'`([^`]+)`', names):
                registered.append((module_name(path), 'QINilpotent.PaperI.' + name))
    if sorted(registered) != sorted(heat):
        for module, name in sorted(set(registered) ^ set(heat)):
            print('Discrepancy in external theorem index', module, name)
        sys.exit('EXTERNAL_RESULTS.md disagrees with the compiled heat references')


root = Path(__file__).resolve().parent
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--list-heat', action='store_true',
                    help='list theorems with the external heat hypothesis in their type')
parser.add_argument('--replay', action='store_true',
                    help='replay project proofs and their library dependencies in a fresh Lean kernel')
args = parser.parse_args()
sp.run([sys.executable, 'inventory.py'], check=True)
check_revisions()
sources = sorted(Path('QINilpotent').rglob('*.lean'))
if not sources:
    sys.exit('No project sources found')
# Challenge is a separate statement module. Only it may contain placeholders.
# Verify.lean audits the library. Comparator checks the exported solution.
library = [Path('QINilpotent.lean'), *sources]
expected = {module_name(file) for file in library}
for file in [Path('Solution.lean'), *library]:
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', file.read_text()):
        sys.exit(f'Untrusted construct in {file}')

# Restrict the printed index to the modules cited in the tables. The axiom and
# proof checks still inspect every declaration in the project.
cited = {module_name(file) for _, report in reports
         for _, file, _ in theorem_link.findall(Path(report).read_text())}
sp.run(['lake', 'build', 'QINilpotent', 'Solution'], check=True)
audit = sp.run(['lake', 'env', 'lean', 'Verify.lean'], text=True, stdout=sp.PIPE,
               env={**os.environ, 'QI_CHECK_STATEMENTS': '\n'.join(sorted(cited))})
theorems = set()
graph = {}
heat = []
for line in audit.stdout.splitlines():
    if line.startswith('theorem '):
        _, module, name = line.split(maxsplit=2)
        theorems.add((module, name))
    elif line.startswith('module '):
        _, module, *imports = line.split()
        graph[module] = imports
    elif line.startswith('heat '):
        _, module, name = line.split()
        heat.append((module, name))
    else:
        print(line)
if audit.returncode:
    sys.exit('The compiled declaration audit failed')
if expected != graph.keys():
    for mod in sorted(expected - graph.keys()):
        print('Missing import', mod)
    for mod in sorted(graph.keys() - expected):
        print('Missing source file', mod)
    sys.exit('Source files and imported modules disagree')


def dependencies(entry):
    """Transitive closure of the project imports recorded by Lean."""
    found = set()
    todo = [entry]
    while todo:
        module = todo.pop()
        if module not in found:
            found.add(module)
            todo.extend(graph[module])
    return found


for module, imports in graph.items():
    for dep in imports:
        if module.startswith('QINilpotent.Common.') and not dep.startswith('QINilpotent.Common.'):
            sys.exit(f'Common code depends on a paper in {module}')
        if module.startswith('QINilpotent.PaperII.') and dep.startswith('QINilpotent.PaperI.'):
            sys.exit(f'Reverse dependency in {module}')
for route, other in [('First', 'Second'), ('Second', 'First')]:
    deps = dependencies(f'QINilpotent.PaperII.SimplyConnected.{route}')
    if f'QINilpotent.PaperII.{route}Proof.Global' not in deps:
        sys.exit(f'Missing proof entry point for {route}')
    for dep in deps:
        if dep.startswith(f'QINilpotent.PaperII.{other}Proof.'):
            sys.exit(f'{route} proof imports {dep}')
        if route == 'Second' and dep == 'QINilpotent.PaperII.TripleSelection.Volumes':
            sys.exit('Second proof imports the volume comparison')
    print(f'{route} proof uses {len(deps)} project modules.')
check_statements(theorems, heat)
check_heat_register(heat)
for module, name in heat:
    if not name.startswith('QINilpotent.PaperI.Estimates.Heat.') or not module.startswith((
            'QINilpotent.PaperI.AuditTime.', 'QINilpotent.PaperI.EstimateDrift.',
            'QINilpotent.PaperI.EstimateFR.', 'QINilpotent.PaperI.EstimatePotential.',
            'QINilpotent.PaperI.EstimateTime.', 'QINilpotent.PaperI.HeatHaar.',
            'QINilpotent.PaperI.HeatRandom.', 'QINilpotent.PaperI.HeatRepresentations.',
            'QINilpotent.PaperI.HeatSymmetry.')):
        sys.exit(f'Unexpected heat hypothesis in {name}')
    if args.list_heat:
        print(name, 'in', module.replace('.', '/') + '.lean')
print(f'Found {len(heat)} supplementary theorem types mentioning the heat statement.')
print('Checked both uses of the direct estimate and the classification without the heat input.')
print(f'Verified coverage of all {len(sources)} project sources and the root module.', flush=True)
if args.replay:
    sp.run(['lake', 'env', 'lean', '-j2', '--run', 'Replay.lean'], check=True)
    print('Fresh kernel replay succeeded.')
