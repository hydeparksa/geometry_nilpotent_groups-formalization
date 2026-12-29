"""Reconcile the frozen manuscript statements with checked Lean declarations."""
from pathlib import Path
import re, json, hashlib, sys, os

base = Path(__file__).resolve().parent
papers = Path(os.environ['QI_PAPERS']).resolve() if 'QI_PAPERS' in os.environ else None
snapshot = base / 'inventory.json'

def inventory():
    if papers is None:
        sys.exit('Set QI_PAPERS to the final-paper directory to regenerate the inventory.')
    data = dict(files={}, statements={}, citations={}, lines={})
    for paper, master in [('PaperI','qi-rigidity'), ('PaperII','carnot-affinity')]:
        source = (papers / (master+'.tex')).read_text()
        for part in re.findall(r'\\input\{([^}]+/[^}]+)\}',source):
            file = papers / (part+'.tex')
            text = file.read_text()
            data['files'][part] = hashlib.sha256(file.read_bytes()).hexdigest()
            for match in re.finditer(r'\\begin\{(thm|prop|cor|lem|mainresult|inputth)\}(?:\[[^]]*\])?\s*\\label\{([^}]+)\}', text):
                kind, label = match.groups()
                data['statements'][paper+'.'+label] = [part,kind]
                token = r'\label{' + label + '}'
                if text.count(token) != 1:
                    sys.exit(f'Expected exactly one occurrence of {token} in {file}')
                data['lines'][paper+'.'+label] = text.count('\n', 0, text.index(token)) + 1
            for key, locator in re.findall(r'\\cite\{([^}]+)\}(?:\*\{([^}]+)\})?', text):
                data['citations'].setdefault(key,[]).append([part,locator])
    data['bibliography'] = hashlib.sha256((papers/'references.bib').read_bytes()).hexdigest()
    return data

if not snapshot.exists() and sys.argv[1:] == ['--freeze']:
    snapshot.write_text(json.dumps(inventory(),indent=2,ensure_ascii=False)+'\n')
frozen = json.loads(snapshot.read_text())
assert len(frozen['statements']) == 136
assert len(frozen['citations']) == 25
if papers is None:
    print('Using frozen TeX locations. Set QI_PAPERS to compare the manuscript sources.')
elif inventory() != frozen:
    sys.exit('Manuscript drift. Review the differences against inventory.json.')
for paper in ['PaperI','PaperII']:
    print(paper,sum(k.startswith(paper+'.') for k in frozen['statements']),'statement labels')
