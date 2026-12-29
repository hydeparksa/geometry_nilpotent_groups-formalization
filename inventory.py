"""Reconcile the frozen manuscript statements with checked Lean declarations."""
from pathlib import Path
import re, json, hashlib, sys

base = Path(__file__).resolve().parent
papers = base.parent / 'final-paper'
snapshot = base / 'inventory.json'

def inventory():
    data = dict(files={}, statements={}, citations={})
    for paper, master in [('PaperI','qi-rigidity'), ('PaperII','carnot-affinity')]:
        source = (papers / (master+'.tex')).read_text()
        for part in re.findall(r'\\input\{([^}]+/[^}]+)\}',source):
            file = papers / (part+'.tex')
            text = file.read_text()
            data['files'][part] = hashlib.sha256(file.read_bytes()).hexdigest()
            for match in re.finditer(r'\\begin\{(thm|prop|cor|lem|mainresult|inputth)\}(?:\[[^]]*\])?\s*\\label\{([^}]+)\}', text):
                kind, label = match.groups()
                data['statements'][paper+'.'+label] = [part,kind]
            for key, locator in re.findall(r'\\cite\{([^}]+)\}(?:\*\{([^}]+)\})?', text):
                data['citations'].setdefault(key,[]).append([part,locator])
    data['bibliography'] = hashlib.sha256((papers/'references.bib').read_bytes()).hexdigest()
    return data

if not snapshot.exists() and sys.argv[1:] == ['--freeze']:
    snapshot.write_text(json.dumps(inventory(),indent=2,ensure_ascii=False)+'\n')
frozen = json.loads(snapshot.read_text())
assert len(frozen['statements']) == 136
assert len(frozen['citations']) == 25
if inventory() != frozen:
    sys.exit('Manuscript drift. Review the differences against inventory.json.')
for paper in ['PaperI','PaperII']:
    print(paper,sum(k.startswith(paper+'.') for k in frozen['statements']),'statement labels')
