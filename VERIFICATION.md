# Verification record

## 29 December 2026 · Joint comparison

The three entries in [Solution.lean](Solution.lean) prove the
[standalone statements](Challenge.lean) of quasi-isometric classification
and global affinity, the latter by two routes. The three intentional
placeholders are confined to the challenge. The solution and library
contain none.

| Local check | Result |
| --- | --- |
| [Comparator](comparator.json) | Accepted in the sandbox with Lean and NanoDa. All three statement comparisons and the axiom check passed. |
| Verified con-ron replay of the solution export | 107,272 declarations accepted |
| Fresh Lean kernel replay of the library and its dependencies | 131,312 declarations accepted |
| Project tables, including generated and private entries | 48,572 entries, including 36,924 theorems and 3,300 private constants |
| [Paper I](AUDIT-PAPER-I.md) | 59 labels, 145 theorem links |
| [Paper II](AUDIT-PAPER-II.md) | 77 labels, 134 theorem links |
| [Palomar preparation](formalization.yaml) | Schema v0.4, pinned toolchain and manifest, licence, Comparator configuration and source scan of 5,719 Lean files |

The counts differ because the exported solution contains the dependencies
of the three named theorems. The library replay also includes supplementary
results. It starts with 48,464 logical project declarations. The project
tables include 92 identical repetitions and 16 compiler declarations outside
the replay. The audit rejects logical dependencies on these compiler
declarations.

### What the checks establish

* The three solution theorems and both applications of the direct estimate
  use only `propext`, `Quot.sound` and `Classical.choice`. The library audit
  found no further logical axioms.
* [Verify.lean](Verify.lean) follows references in theorem types and proof
  bodies. It verifies that the classification uses the first proof of affinity
  and reaches [the direct estimate](HEAT-ESTIMATE.md) through both §11 and
  §14. This check covers the four formulations of the classification as well
  as marked rigidity.
* The [register](EXTERNAL_RESULTS.md) accounts for 19 supplementary theorem
  types. The proofs of `le:heat` and `co:time` from the audited revision
  of Paper I assume a heat kernel theorem. None of the three solution
  theorems depends on these conditional results.
* The [inventory](inventory.json) was compared with the TeX sources at
  `bb97c54`, before [Lemma 3.4](https://github.com/hydeparksa/qi-nilpotent-current/blob/d8ea7edeccad298490a2009330ca567d6ae23d1d/final-paper/rigidity/estimates.tex#L329)
  incorporated the direct argument into Paper I.
  A match of labels and theorem names cannot establish that the formal
  statement expresses the intended mathematics. The separate statement
  audits describe that judgement and its qualifications.

### Reproducing this run

See [the setup instructions](README.md#reproducing-the-checks). The run
used Lean 4.37.1 and the [pinned packages](lake-manifest.json). The
library checks use `python3 check.py --list-heat --replay`. Run
`lake comparator --json` with the toolchain executables on `PATH` for the
joint comparison. The additional con-ron check used `leanexport Solution`
with the comparison and primitive targets selected by the
[Palomar verification scripts](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/scripts/verify_submission.py)
and `con-ron --verified` on the resulting export.

These are local checks using the existing Lake cache. Palomar verifies
a submitted commit separately. No registry review or independent human
peer review is claimed.

<details>
<summary>Earlier verification record · 28 December 2026</summary>

The rest of this file documents the earlier, conditional development.
Its counts, directory layout and fingerprints refer to that snapshot.
See [the preserved record](https://github.com/hydeparksa/geometry_nilpotent_groups-formalization/blob/8ac43b37ce5fafb6f25b246255b664a81b062e7f/VERIFICATION.md)
for the corresponding historical files.

Checked on 28 December 2026 against the drafts of 26 December at commit `9b31e96`.
The fingerprints and counts below refer to that run. For the revised
[manuscripts](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/README.md) see the current [inventory](inventory.json)
and [revision guide](TEX-EDITS.md).

### Mathematical scope

The two proofs of [global affinity](AUDIT-PAPER-II.md) have identical Lean
statements. Both work with the intrinsic horizontal length distance on the
given simply connected Lie group. They share the initial reductions. The
first proves its wall estimates by volume comparisons and the second uses
the relations and the matrix images. The second proof does not use the
first proof's final volume comparison.

The [classification in Paper I](AUDIT-PAPER-I.md) uses the first route
through Paper II. It retains one explicit hypothesis, the portion of
[Fischer and Ruzhansky, Theorem 2.8, pp. 1682–83](https://www.numdam.org/item/AIF_2017__67_4_1671_0.pdf#page=13)
specified in the [external theorem register](EXTERNAL_RESULTS.md). The
register gives the exact type and the proofs of the hypotheses at the
applications. No external theorem is an additional hypothesis of either
proof of global affinity.

| Audit | Labels | Checked links to theorems | Qualifications |
| --- | ---: | ---: | --- |
| [Paper I](AUDIT-PAPER-I.md) | 59 | 145 | 13 rows cite a theorem with the explicit heat input |
| [Paper II](AUDIT-PAPER-II.md) | 73 | 126 | 2 auxiliary statements require the qualifications below |

The [two qualifications](revisions/statements.patch) concern the generating
module in §13 and positive homological degree in §15. Both hold in the
applications. The statements of the main theorems require no amendment.
In Paper I §16 the [weighted argument](REPAIRS.md#i-weighted-symbol) needs
care about suffix degrees. The proposed replacement uses finite descent.

The [checker](check.py) matches the labels, TeX locations, status marks,
Lean names and modules. Comparing the meanings of statements with their
formal counterparts is a mathematical review. A formal proof of a result
does not certify every intermediate argument in the draft. The
[revision guide](TEX-EDITS.md) distinguishes these issues.

### Lean checks

Run the following command in this directory after the [initial setup](README.md#reproducing-the-checks).

```sh
python3 check.py --list-heat --replay
```

Lean 4.37.1 and the [pinned packages](lake-manifest.json) were used.
The project build and both kernel replays passed.

| Quantity | Value |
| --- | ---: |
| Project modules, including the root | 5,669 |
| Common sources | 93 |
| Paper I sources | 2,984 |
| Paper II sources | 2,591 |
| Entries in the compiled project tables | 48,272 |
| Theorem entries | 36,656 |
| Private entries | 3,237 |
| Distinct names after checking 88 identical repetitions | 48,184 |
| Project constants replayed by the kernel | 48,168 |
| Replayed declarations including all required library dependencies | 130,963 |

[Verify.lean](Verify.lean) checks every project entry. The only axioms
found were `propext`, `Classical.choice` and `Quot.sound`. The external
heat statement is a theorem argument, so an axiom check alone could not
detect it. The separate type check found 97 theorem types mentioning its
two formulations. It checked the [register](EXTERNAL_RESULTS.md#index-of-theorem-types)
and the propagation of the input through dependencies. These occurrences
include comparison lemmas about the hypothesis itself.

[Replay.lean](Replay.lean) starts with an empty kernel environment. Five
constructor index primitives and eleven partial compiler definitions are
outside the logical declarations. A dependency on such code in a logical
proof would fail the check. The replay includes the types and bodies used
in the proofs. It excludes unrelated library declarations.

For a separate compilation the project sources were copied to an empty
build tree. The search path contained its own output directory, the pinned
toolchain and the dependency packages. It contained no project output
from Lake. The first run compiled all 5,668 modules then present. After
the [comparison of hull topologies](QINilpotent/PaperI/HullClosure/Jets.lean)
was added, the new module, three changed modules and every transitive
importer were built again, 34 modules in total. The remaining 5,635 used
the independent build of unchanged sources. The final source trees were
compared byte for byte. The independent build and the Lake build gave
the same audit counts and the same kernel replay of 130,963 declarations.

### Editorial checks

The [revision guide](TEX-EDITS.md) indexes 161 mathematical notes in
[REPAIRS.md](REPAIRS.md). They comprise two statement corrections,
thirteen clarifications, 124 alternative arguments or simplifications,
thirteen connected choices and nine background notes. Each of the twenty
patch hunks is linked once to its source and note.

On separate copies, the two corrections alone and then all three patches
were applied with zero fuzz. Each pair of articles was built using
`latexmk -pdf` with pdfLaTeX, BibTeX and MakeIndex.

| Reading | Paper I pages | Paper II pages |
| --- | ---: | ---: |
| Statement corrections alone | 78 | 74 |
| All proposed changes | 79 | 75 |
| Marked copies including the linked opening page | 80 | 76 |

Both bibliographies and all four indices built. No unresolved reference,
multiply defined label, overfull box or rejected index entry remained.
The usual MakeIndex rerun reminders were satisfied by subsequent pdfLaTeX
passes. The final indices accepted 123 subject entries and 49 notation
entries for Paper I, and 111 and 30 respectively for Paper II.

To regenerate the two [reading copies](TEX-EDITS.md#reading-copies), run
`python3 revisions/preview.py`. Each of the 23 links on the two opening
pages was checked, as was the return link on every article page. With the
two opening pages and the return links set aside, the text extracted by
`pdftotext -raw` agreed page by page with the unmarked build of the
proposed changes.

### Source fingerprints

These are SHA-256 digests of the project sources and package versions,
the two drafts and their build inputs, the three patches, and the
verification and editorial files, in that order. The record itself and
generated output are excluded. Run the Python fragment in this directory.

```text
01041255818bdb0e04f815f322e4012b2fdc8ca3af40028141747f284c65d802
c794c931500bde8ba76b6a6650210dc14de37b8dea80c5a6c4f5eab833e88401
f710aa365ce4b26fa75df0a4b0afef4e92e94dd6455117a02edd5aea71283986
e9e41cc527a60a2c94fde8d15a578bd5f11077583caba343e3e9a19b8b109a67
```

```python
from pathlib import Path
from hashlib import sha256

def digest(paths):
    h = sha256()
    for p in sorted(paths):
        h.update(p.as_posix().encode() + b'\0' + sha256(p.read_bytes()).digest())
    return h.hexdigest()

f = Path('../final-paper')
print(digest([*Path('QINilpotent').rglob('*.lean'), Path('QINilpotent.lean'),
              Path('lake-manifest.json'), Path('lakefile.toml'), Path('lean-toolchain')]))
print(digest([*f.rglob('*.tex'), f/'references.bib', f/'.latexmkrc']))
print(digest(list(Path('revisions').glob('*.patch'))))
print(digest([*Path('revisions').glob('*.py'), *Path('revisions').glob('*.tex'),
              Path('Verify.lean'), Path('Replay.lean'), Path('check.py'),
              Path('inventory.py'), Path('inventory.json'),
              *(p for p in Path('.').glob('*.md') if p.name != 'VERIFICATION.md')]))
```

</details>
