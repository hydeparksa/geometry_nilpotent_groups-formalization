"""Build the two marked reading copies without changing the research drafts."""
from difflib import SequenceMatcher
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
baseline = '9b31e96bdd228b8b2e5a60ad8ee810931cef54b0'
output = here.parent / 'output' / 'pdf'
sources = {'rigidity': 'qi-rigidity', 'affinity': 'carnot-affinity'}
patches = ('statements.patch', 'paper-i.patch', 'paper-ii.patch')

# The keys are the first affected lines of the frozen files. A proposal
# can involve several passages, including two changes in the same hunk.
topics = {
    'rigidity': {
        ('introduction', 106): (1, 'Common constants in a regular hull'),
        ('hull', 39): (2, 'The rebasing identity at every sample'),
        ('estimates', 259): (3, 'Transposition of the estimates on pairings'),
        ('estimates', 330): (3, 'Symmetrisation of the word expression'),
        ('estimates', 380): (3, 'Taking the heat limit before estimating moments'),
        ('returns', 37): (4, 'Continuity on compact word boxes'),
        ('returns', 159): (4, 'A continuous replacement for the drift argument'),
        ('returns', 163): (4, 'Differentiation on the free group'),
        ('returns', 169): (4, 'Translating the differentiated kernel'),
        ('loops', 220): (10, 'The nilpotency class of the discrepancy ideal'),
        ('trace', 317): (11, 'Removing the time letter by restriction'),
        ('third_endpoint', 244): (16, 'Finite descent for the weighted equations'),
        ('moving', 37): (18, 'Almost sure agreement for a limiting law'),
        ('moving', 147): (18, 'Comparing two smoothings on a common subsequence'),
    },
    'affinity': {
        ('introduction', 268): (1, 'Compatible choices of positive roots'),
        ('reduction', 227): (2, 'Integration along the generator lines'),
        ('reduction', 416): (2, 'Polynomial growth and horizontal lifting'),
        ('reduction', 1234): (4, 'The retraction and the relative interior of the face'),
        ('reduction', 1736): (5, 'Integrating tests on individual leaves'),
        ('reduction', 1740): (5, 'A countable family of weights detecting the event'),
        ('split', 16): (13, 'Finite dimension of the generating module'),
        ('split', 560): (14, 'Borel recovery of the enlarged plane'),
        ('split', 725): (15, 'Positive homological degree in the sign test'),
    },
}

covers = {
    'rigidity': r"""
\def\revnumber{I}
\def\revtitle{Quasi-isometric rigidity of simply connected nilpotent Lie groups}
\def\revlegend{The fourteen passages in \textcolor{revclarify}{green} clarify seven points in the proofs and definitions.
The statements of the main theorems are unchanged.}
\def\revnote{In \S16 the letters \(X,Y,E'\) have degrees \(1,k+1,1\).
The proposed descent avoids choosing a suffix of a prescribed degree.
In \S18 the comparison keeps both the density and the subsequence fixed.
The Lean proof of classification uses the heat kernel theorem of Fischer
and Ruzhansky as an explicit hypothesis.}
""",
    'affinity': r"""
\def\revnumber{II}
\def\revtitle{Global bilipschitz rigidity of Carnot groups}
\def\revlegend{Two qualifications of auxiliary results appear in
\textcolor{revqualify}{red}. Six clarifications affect the seven passages in
\textcolor{revclarify}{green}. The main theorem is unchanged.}
\def\revnote{Both extra conditions hold in the applications. Each of the two
proofs of global affinity has been formalised in Lean. They share the
preliminary reductions and supply separate arguments for the wall estimates.}
""",
}


# Group related changes on the first page of each reading copy.
headings = {
    'rigidity': {0: 'Regular hulls', 2: 'Estimates and return to the action',
                 9: 'The class bound and the weighted equations', 12: 'Moving basepoints'},
    'affinity': {0: 'Qualifications', 2: 'Positive roots and horizontal equations',
                 5: 'Faces, leaves and planes'},
}
explanations = {
    ('split', 16): 'The highest labels in the new Cartan column must be integral.',
    ('split', 725): 'For empty support the unit in degree zero would pass the parity test.',
    ('introduction', 268): 'Order by the restricted chamber, then handle roots of zero restriction.',
    ('reduction', 227): 'Successive normalisers reduce the argument to a scalar distance.',
    ('reduction', 416): r'The polynomial bound and normalisation give \(pF=p\).',
    ('reduction', 1234): 'The retraction makes the inclusion injective on Lie algebra homology.',
    ('reduction', 1736): 'Right invariance removes the derivative of the auxiliary bump.',
    ('reduction', 1740): 'A pair of covectors separates a line from two other lines.',
    ('split', 560): 'Measurable recovery allows the use of bounded Borel weights.',
}


def mark(root, section, master, drafts):
    entries = {}
    for tex in (root / section).glob('*.tex'):
        original = (drafts / section / tex.name).read_text().splitlines()
        updated = tex.read_text().splitlines()
        if original == updated:
            continue
        for op, i, _, start, stop in SequenceMatcher(None, original, updated,
                                                    autojunk=False).get_opcodes():
            if op == 'equal':
                continue
            key = (tex.stem, i + 1)
            number, title = topics[section][key]
            colour = 'revqualify' if section == 'affinity' and number in (13, 15) else 'revclarify'
            label = f'{tex.stem.replace("_", "")}-{i+1}'
            # Preserve the surrounding paragraph breaks and keep every label
            # on the very line of the proposed text.
            while start < stop and not updated[start].strip():
                start += 1
            while start < stop and not updated[stop - 1].strip():
                stop -= 1
            if start == stop:
                raise ValueError(f'No visible text for {key}')
            updated[start] = (rf'\begingroup\color{{{colour}}}\phantomsection\label{{rev:{label}}}'
                              + updated[start])
            updated[stop - 1] += r'\endgroup{}'
            entries[key] = rf'\revrow{{{label}}}{{{colour}}}{{{number}}}{{{title}}}'
        tex.write_text('\n'.join(updated) + '\n')
    if set(entries) != set(topics[section]):
        raise ValueError(f'The review index needs updating for {section}')
    keys = list(topics[section])
    if section == 'affinity':
        keys = sorted(keys, key=lambda k: topics[section][k][0] not in (13, 15))
    rows = []
    for i, key in enumerate(keys):
        if i in headings[section]:
            rows.append(r'\revgroup{' + headings[section][i] + '}')
        rows.append(entries[key] + '{' + explanations.get(key, '') + '}')
    index = '\n'.join(rows)
    (root / f'{master}-edits.tex').write_text(index + '\n')
    file = root / (master + '.tex')
    text = file.read_text().replace('pdfsubject={Research draft}',
                                    'pdfsubject={Reading copy with proposed changes}')
    text = text.replace(r'\begin{abstract}', covers[section] + r'\input{guide}' + '\n'
                        + r'\begin{abstract}')
    file.write_text(text)


def build():
    if not os.environ.get('QI_PAPERS'):
        raise SystemExit('Set QI_PAPERS to final-paper in the original manuscript checkout.')
    repo = Path(os.environ['QI_PAPERS']).resolve().parent
    work = here.parent / 'tmp' / 'pdfs'
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as folder:
        root = Path(folder) / 'final-paper'
        # The patches and the numbered highlights refer to the December 26 text.
        drafts = Path(folder) / 'original'
        tree = baseline + ':final-paper'
        paths = subprocess.check_output(
            ['git', 'ls-tree', '-r', '--name-only', '--full-tree', tree], cwd=repo, text=True)
        for name in paths.splitlines():
            if not name.endswith(('.tex', '.bib', '.latexmkrc')):
                continue
            target = drafts / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(subprocess.check_output(
                ['git', 'show', tree + '/' + name], cwd=repo))
        shutil.copytree(drafts, root)
        for patch in patches:
            subprocess.run(['patch', '--batch', '--forward', '--fuzz=0', '-p1',
                            '-i', str(here / patch)], cwd=folder, check=True)
        shutil.copyfile(here / 'guide.tex', root / 'guide.tex')
        for section, master in sources.items():
            mark(root, section, master, drafts)
        result = subprocess.run(['latexmk', '-pdf', '-halt-on-error', '-interaction=nonstopmode'],
                                cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            raise RuntimeError('\n'.join(result.stdout.splitlines()[-75:]))
        for master in sources.values():
            log = (root / (master + '.log')).read_text(errors='replace')
            issues = [line for line in log.splitlines() if
                      re.search(r'Overfull|undefined|multiply defined|destination with the same|^!', line)]
            if issues:
                raise RuntimeError(f'{master} needs review\n' + '\n'.join(issues))
        output.mkdir(parents=True, exist_ok=True)
        for master in sources.values():
            dest = output / (master + '-review.pdf')
            shutil.copyfile(root / (master + '.pdf'), dest)
            print(dest)


if __name__ == '__main__':
    build()
