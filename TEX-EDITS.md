# Manuscript revisions

## 29 December 2026

Paper I presents the correction of the mean as a deformation problem in
§1.4 and groups the proof and its consequences into five parts. Paper II
explains four principles in §1.4 and extracts the Liouville principle,
highest vector test, parallel leaves lemma and constant Gauss map criterion.
The [Paper II audit](AUDIT-PAPER-II.md) records the correspondence of each
with the existing Lean arguments. The original 132 labelled statements
retain their wording. The source links below follow the revised texts.

## 28 December 2026

The [revised papers](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/README.md) incorporate both changes of
hypothesis and all thirteen clarifications arising from the formalisation.
The links to TeX point to the revised passages. The patches and marked
reading copies record the first set of edits to the 26 December drafts
at commit `9b31e96`. They precede the further simplifications listed below.
The [mathematical notes](REPAIRS.md) preserve the arguments and alternatives.
The [Paper I audit](AUDIT-PAPER-I.md) and
[Paper II audit](AUDIT-PAPER-II.md) connect each numbered statement to
the Lean theorems. The [proof guide](PROGRESS.md) describes the intermediate
results. The [register of external results](EXTERNAL_RESULTS.md) gives the
one published theorem retained as a hypothesis.

## Historical reading copies

Paper I with proposed edits (`output/pdf/qi-rigidity-review.pdf`) and
Paper II with proposed edits (`output/pdf/carnot-affinity-review.pdf`)
open with a clickable list of changes. In Paper II read the two
qualifications in red first. Green marks clarifications in both articles.
Each page has a link back to its list. Page numbers in the lists refer
to these copies.

The index below groups the proposals by mathematical issue. One issue can
affect several places. The seven clarifications in Paper I concern fourteen
passages. The six in Paper II concern seven passages. The two qualifications
each affect one further passage. The patches give the exact replacements,
including the text to be deleted.

To reproduce the reading copies, run `python3 revisions/preview.py`
from this directory with `QI_PAPERS` pointing to `final-paper` in a manuscript checkout containing that commit. The [script](revisions/preview.py) applies the three
patches in a temporary copy and builds both articles with `latexmk -pdf`,
BibTeX and MakeIndex. Only the two PDFs in `output/pdf` are replaced.
The [opening page](revisions/guide.tex) and highlighting are for review
and are absent from the patches. The [verification record](VERIFICATION.md)
includes both sets of typesetting checks.

## Suggested wording

Three independent files give the proposed text. Their paths start at the
repository root. The index below links the edits to their mathematical
justification.

| File | Scope | Notes |
| --- | --- | --- |
| [Two qualifications](revisions/statements.patch) | Paper II §§13 and 15 | The two entries marked **Correct** |
| [Paper I](revisions/paper-i.patch) | §§1–4, 10–11, 16 and 18 | Seven entries marked **Clarify** |
| [Paper II](revisions/paper-ii.patch) | Introduction and §§2, 4–5 and 14 | Six entries marked **Clarify** |

The numbered patch links in the index refer to the original proposals.
The patches have already been incorporated. To inspect the changes from
the repository root, use `git diff 9b31e96 -- final-paper/*.tex final-paper/*/*.tex`.

## Two changes to statements

Both concern auxiliary results in Paper II. The intended applications already
meet the conditions. Neither requires a change to a main theorem.

1. In [§13, before the first lemma](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L16),
   specify that the generating module is finite dimensional. This ensures
   that the new column of the Cartan matrix has integral entries. See the
   [example with highest label one half](REPAIRS.md#split-root).
2. In [§15, the sign lemma](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L716), exclude
   the unit in degree zero. When the face has empty support the conditions
   on its simple-root coefficients are vacuous. See the
   [degree check](REPAIRS.md#split-sign).

These two replacements are independent. In §15 “degree” in the added
phrase counts exterior factors. The parameter \(n\) in the weight still
counts the sum of the layer indices.

~~~diff
--- a/final-paper/affinity/split.tex
+++ b/final-paper/affinity/split.tex
@@ -15,3 +15,3 @@
 simple lowerings $F_i$. Let $\mathfrak r$ be a graded Lie algebra
-generated in degree one by an irreducible $\mathfrak k$-module
+generated in degree one by a finite-dimensional irreducible $\mathfrak k$-module
 with highest vector $x$ and weight $\mu$, with $\mathfrak k$
@@ -724,3 +724,4 @@
 Suppose $\mathfrak r$ has a non-zero homogeneous real homology
-class of weight $n\mu-\xi$ killed by all internal raisings.
+class of positive homological degree and weight $n\mu-\xi$,
+killed by all internal raisings.
 Suppose $n$ and all $t_\alpha$ are even, each $t_\alpha>0$
~~~

## Earlier corrections already in the drafts

The [December mathematical audit](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/review/mathematical-audit.md)
records four issues resolved before this formalisation. Keep the following
points when shortening the proofs.

* In [Paper I, the derived flow](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/loops.tex#L92)
  improve **each** potentially extremal coordinate at a fixed common height
  before taking the maximum. This gives the necessary factor of one half
  in [the bound on the power infimum](QINilpotent/PaperI/AuditLoop/Kappa.lean).
* In [Paper I, the moving window](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/third_endpoint.tex#L61)
  the dyadic index is \(\lfloor hn\rfloor\). Use uniformity in the images
  of the letters before integrating over the auxiliary parameter. The
  [alternative area estimate](REPAIRS.md#i-an-affine-estimate-at-the-critical-area)
  is another route to the required endpoint.
* In Paper II retain almost everywhere invertibility in the
  [branch](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/branches.tex#L104) and
  [flux](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/flux.tex#L22) arguments. For singular
  projections the cofactor equation alone gives neither conclusion.
  The second proof uses [a different rank condition](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/leaves.tex#L70).
* In [Paper II, generation of the face](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/roots.tex#L107)
  use [the spanning orbit](QINilpotent/PaperII/Span/Conclusion.lean).
  Irreducibility for the identity component is obtained later.

## Further simplifications incorporated

* **Paper I, §§4–5.** [Finite differences](REPAIRS.md#i-return-difference)
  identify the invariant limit. [Averaging the split defect](REPAIRS.md#i-averaging-the-split-defect)
  replaces the translated grid. The [relative gauge](REPAIRS.md#i-constancy-of-the-relative-gauge)
  and [comparison on two rays](REPAIRS.md#i-comparison-on-two-rays) are treated directly.
  The transport estimate is retained for its later use in the heat argument.
* **Paper I, §§7, 13 and 15.** One [subdivision estimate](REPAIRS.md#i-horizontal-lifting-by-subdivision)
  gives stability and [nets](REPAIRS.md#i-nets-without-iterated-integrals).
  The map descends through the [relation subgroup](REPAIRS.md#i-the-extension-as-a-quotient).
  The [dual rows](REPAIRS.md#i-dual-rows) are identified before changing lifts.
  A [rank test](REPAIRS.md#i-rank) detects the common kernel.
* **Paper II, §§3 and 7.** A [single integration by parts](REPAIRS.md#ii-divergence)
  yields both divergence identities. The [chart](REPAIRS.md#ii-choose-the-complement-before-the-local-chart),
  [edge](REPAIRS.md#ii-the-end-of-the-edge-argument) and
  [path](REPAIRS.md#ii-a-direct-proof-of-the-path-lemma) arguments use the direct linear algebra.
* **Paper II, §17.** [Finite differences on fibres](REPAIRS.md#ii-differences)
  allow interpolation on a finite union of fibres. Returning secants recover
  the derivatives even when signs cancel.
* **Changes that belong together.** In Paper I §8 the interpolation argument
  changes the later linearisation. In §§19–20 the same generating function
  works for the two contact constructions. The choice of geometric scales
  in §20 requires the half-period estimate for the resulting joining.
  In Paper II §§19 and 22, sharing the five diagrams requires the
  [second derivation of the wall estimates](REPAIRS.md#ii-shared-walls)
  and [tests on the two extra rows](REPAIRS.md#ii-extra-rows).
  The separate diagram argument of the draft is another option.

## Index of notes by source

Read the first two columns to locate the passage, then follow the subject
link for the argument and its Lean references. **Correct** refers to the
two changes above. **Clarify** makes a convention or proof step explicit.
**Option** offers a different proof or a simplification. Adopted options are marked **(used)**. **Linked** flags
choices to assess together. **Background** records an internal construction
or explains the scope of the comparison. Several notes discuss more than
one possible presentation. The classifications concern the mathematical
changes relevant to editing the papers. Routine Lean refactoring is outside
this register.

### Paper I and common preliminaries

| Section | TeX source | Action | Note |
| --- | --- | --- | --- |
| Both | [I introduction.tex L57](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/introduction.tex#L57), [II introduction.tex L14](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/introduction.tex#L14) | Background | [Global exponential coordinates](REPAIRS.md#intro-notes) |
| 1–2 | [I introduction.tex L103](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/introduction.tex#L103), [hull.tex L37](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L37) | Clarify [1](revisions/paper-i.patch#L3) [2](revisions/paper-i.patch#L15) | [Uniform coarse density and pointwise rebasing](REPAIRS.md#i-rebasing) |
| 2 | [hull.tex L56](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L56) | Option | [Smooth by successive interpolation on a net](REPAIRS.md#i-hull-net) |
| 2, 18 | [hull.tex L68](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L68), [moving.tex L129](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/moving.tex#L129) | Background | [The topology of the compact hull](REPAIRS.md#i-hull-topology) |
| 2 | [hull.tex L71](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L71) | Background | [Obtain an ergodic law on the hull](REPAIRS.md#i-hull-law) |
| 2, 7 | [hull.tex L177](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L177), [geometry.tex L132](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/geometry.tex#L132) | Background | [Construct the free model in maximal dimension](REPAIRS.md#i-free-model) |
| 2, 18 | [hull.tex L215](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L215), [moving.tex L14](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/moving.tex#L14) | Background | [Pass from pointwise to local uniform convergence](REPAIRS.md#i-moving-uniform) |
| 2 | [hull.tex L331](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L331) | Option | [Construct the common cuts directly](REPAIRS.md#i-construct-the-common-cuts-directly) |
| 2, 20, 21 | [hull.tex L343](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L343), [threshold.tex L95](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/threshold.tex#L95), [ambiguity.tex L186](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/ambiguity.tex#L186) | Option | [Use the same bounded average for the cut and the rate](REPAIRS.md#i-standard-band) |
| 2 | [hull.tex L265](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L265) | Option | [Deduce the conditional means from the cuts](REPAIRS.md#i-deduce-the-conditional-means-from-the-cuts) |
| 2 | [hull.tex L155](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L155) | Option | [Sublinearity from the same cuts](REPAIRS.md#i-sublinearity-from-the-same-cuts) |
| 2 | [hull.tex L144](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L144) | Option | [Scaled word charts](REPAIRS.md#i-scaled-word-charts) |
| 2 | [hull.tex L183](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L183) | Option | [Doubling on a ray](REPAIRS.md#i-doubling-on-a-ray) |
| 2 | [hull.tex L47](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L47), [hull.tex L94](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L94) | Option | [Weak Maurer–Cartan identity after gauging](REPAIRS.md#i-weak-maurer-cartan-identity-after-gauging) |
| 3–4 | [estimates.tex L139](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/estimates.tex#L139), [returns.tex L390](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/returns.tex#L390) | Linked | [Prove the moment estimates on the probability space](REPAIRS.md#i-moment-transfer) |
| 3 | [estimates.tex L348](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/estimates.tex#L348) | Clarify [text](revisions/paper-i.patch#L54) | [Localise after taking long derivatives](REPAIRS.md#i-localisation) |
| 3 | [estimates.tex L85](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/estimates.tex#L85) | Option | [Uniformity by sampling jets](REPAIRS.md#i-uniformity-by-sampling-jets) |
| 3 | [estimates.tex L319](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/estimates.tex#L319) | Clarify [text](revisions/paper-i.patch#L39) | [Symmetrise a word expression](REPAIRS.md#i-symmetrise-a-word-expression) |
| 3 | [estimates.tex L381](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/estimates.tex#L381) | Option | [Telescope the heat identity on long right derivatives](REPAIRS.md#i-heat-octaves) |
| 3–4 | [estimates.tex L231](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/estimates.tex#L231), [estimates.tex L285](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/estimates.tex#L285), [returns.tex L19](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/returns.tex#L19), [returns.tex L156](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/returns.tex#L156) | Clarify [1](revisions/paper-i.patch#L27) [2](revisions/paper-i.patch#L67) [3](revisions/paper-i.patch#L83) | [Pairings, continuity and assumptions on the drift](REPAIRS.md#i-pairings) |
| 4 | [returns.tex L75](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/returns.tex#L75) | Option **(used)** | [Identify the invariant limit by differences](REPAIRS.md#i-return-difference) |
| 4 | [returns.tex L242](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/returns.tex#L242) | Option **(used)** | [Averaging the split defect](REPAIRS.md#i-averaging-the-split-defect) |
| 4 | [returns.tex L327](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/returns.tex#L327) | Option | [Subtract the first moments from a single translate](REPAIRS.md#i-affine-test) |
| 5 | [residuals.tex L52](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/residuals.tex#L52) | Option **(used)** | [Constancy of the relative gauge](REPAIRS.md#i-constancy-of-the-relative-gauge) |
| 5 | [residuals.tex L97](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/residuals.tex#L97) | Option **(used)** | [Comparison on two rays](REPAIRS.md#i-comparison-on-two-rays) |
| 5 | [residuals.tex L193](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/residuals.tex#L193) | Option | [Transport on the inner subgroup](REPAIRS.md#i-transport-on-the-inner-subgroup) |
| 6 | [flag.tex L121](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/flag.tex#L121) | Option | [Asymmetric weights without curve selection](REPAIRS.md#i-asymmetric-weights-without-curve-selection) |
| 6 | [flag.tex L21](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/flag.tex#L21) | Option | [Rational weights and invariance](REPAIRS.md#i-rational-weights-and-invariance) |
| 7 | [geometry.tex L386](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/geometry.tex#L386) | Option | [Surjectivity by degree](REPAIRS.md#i-surjectivity-by-degree) |
| 7 | [geometry.tex L101](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/geometry.tex#L101) | Option **(used)** | [Horizontal lifting by subdivision](REPAIRS.md#i-horizontal-lifting-by-subdivision) |
| 7 | [geometry.tex L459](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/geometry.tex#L459) | Option | [Inverse over the ordinary cone](REPAIRS.md#i-inverse-over-the-ordinary-cone) |
| 7 | [geometry.tex L421](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/geometry.tex#L421) | Option **(used)** | [The extension as a quotient](REPAIRS.md#i-the-extension-as-a-quotient) |
| 7 | [geometry.tex L151](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/geometry.tex#L151) | Option | [Bisection of the logarithm](REPAIRS.md#i-bisection-of-the-logarithm) |
| 7 | [geometry.tex L292](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/geometry.tex#L292) | Option **(used)** | [Nets without iterated integrals](REPAIRS.md#i-nets-without-iterated-integrals) |
| 8 | [cones.tex L69](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/cones.tex#L69) | Option | [Normal periods before the quotient](REPAIRS.md#i-normal-periods-before-the-quotient) |
| 8 | [cones.tex L222](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/cones.tex#L222) | Linked | [Interpolate columns in place of minimising](REPAIRS.md#i-interpolate-columns-in-place-of-minimising) |
| 8 | [cones.tex L245](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/cones.tex#L245) | Linked | [The box and the records of the error](REPAIRS.md#i-the-box-and-the-records-of-the-error) |
| 8 | [cones.tex L353](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/cones.tex#L353) | Linked | [Cancel along a ray](REPAIRS.md#i-cancel-along-a-ray) |
| 8 | [cones.tex L301](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/cones.tex#L301) | Linked | [Use fixed inward scales](REPAIRS.md#i-use-fixed-inward-scales) |
| 8 | [cones.tex L466](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/cones.tex#L466) | Linked | [Test just the triples above weight two](REPAIRS.md#i-test-just-the-triples-above-weight-two) |
| 8 | [cones.tex L370](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/cones.tex#L370) | Linked | [Linearise before taking the quotient](REPAIRS.md#i-linearise-before-taking-the-quotient) |
| 8 | [cones.tex L510](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/cones.tex#L510), [geometry.tex L21](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/geometry.tex#L21) | Option | [One scalar chord for detection](REPAIRS.md#i-one-scalar-chord-for-detection) |
| 9 | [powers.tex L199](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/powers.tex#L199) | Option | [Close the symbol system](REPAIRS.md#i-close-the-symbol-system) |
| 10–11 | [loops.tex L179](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/loops.tex#L179), [trace.tex L70](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/trace.tex#L70) | Clarify [1](revisions/paper-i.patch#L122) [2](revisions/paper-i.patch#L137) | [The intrinsic class and the list for the trace](REPAIRS.md#i-intrinsic) |
| 12 | [transport.tex L66](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/transport.tex#L66) | Option | [Conjugate before differentiating](REPAIRS.md#i-conjugate-before-differentiating) |
| 12 | [transport.tex L199](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/transport.tex#L199) | Option | [Find a fixed positive tensor one operator at a time](REPAIRS.md#i-single-raising) |
| 12 | [transport.tex L364](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/transport.tex#L364) | Option | [Read the diagonal action on the passive forms](REPAIRS.md#i-passive-eigen) |
| 13 | [hessian.tex L90](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hessian.tex#L90), [hessian.tex L242](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hessian.tex#L242) | Option **(used)** | [Read the dual rows before changing the section](REPAIRS.md#i-dual-rows) |
| 14 | [heat.tex L525](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/heat.tex#L525) | Option | [Spanning the third component](REPAIRS.md#i-spanning-the-third-component) |
| 14 | [heat.tex L318](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/heat.tex#L318) | Option | [Estimate the original alternating area](REPAIRS.md#i-estimate-the-original-alternating-area) |
| 14 | [heat.tex L206](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/heat.tex#L206), [heat.tex L260](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/heat.tex#L260) | Option | [Use one rational list at two heights](REPAIRS.md#i-use-one-rational-list-at-two-heights) |
| 15 | [kernel.tex L24](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/kernel.tex#L24) | Option **(used)** | [A rank test for the common kernel](REPAIRS.md#i-rank) |
| 16 | [third_endpoint.tex L45](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/third_endpoint.tex#L45) | Option | [An affine estimate at the critical area](REPAIRS.md#i-an-affine-estimate-at-the-critical-area) |
| 16 | [third_endpoint.tex L244](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/third_endpoint.tex#L244), [powers.tex L213](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/powers.tex#L213) | Clarify [text](revisions/paper-i.patch#L151) | [Close the weighted character argument](REPAIRS.md#i-weighted-symbol) |
| 17 | [lift.tex L157](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/lift.tex#L157) | Option | [Calculate the correction directly](REPAIRS.md#i-calculate-the-correction-directly) |
| 17 | [lift.tex L31](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/lift.tex#L31) | Option | [Cycle cancellation without a long letter](REPAIRS.md#i-cycle-cancellation-without-a-long-letter) |
| 18 | [moving.tex L29](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/moving.tex#L29), [hull.tex L56](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L56) | Clarify [1](revisions/paper-i.patch#L177) [2](revisions/paper-i.patch#L188) | [Independence of the smoothing for a prescribed law](REPAIRS.md#i-smoothing) |
| 18 | [moving.tex L126](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/moving.tex#L126), [moving.tex L204](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/moving.tex#L204) | Linked | [Lift a prescribed density to the free group](REPAIRS.md#i-lift-law) |
| 18 | [moving.tex L135](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/moving.tex#L135) | Background | [Decompose the specified invariant law](REPAIRS.md#i-resolve-law) |
| 18 | [moving.tex L223](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/moving.tex#L223) | Option | [Contract the whole fibre at once](REPAIRS.md#i-moving-contract) |
| 18 | [moving.tex L255](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/moving.tex#L255) | Option | [Discrete radii for the ordered moments](REPAIRS.md#i-discrete-radii-for-the-ordered-moments) |
| 18 | [moving.tex L327](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/moving.tex#L327) | Option | [Real logarithms](REPAIRS.md#i-real-logarithms) |
| 19 | [examples.tex L8](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/examples.tex#L8) | Option | [Central correction with the same support](REPAIRS.md#i-central-correction-with-the-same-support) |
| 19–20 | [examples.tex L62](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/examples.tex#L62), [threshold.tex L139](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/threshold.tex#L139) | Linked | [One generating function for both contact maps](REPAIRS.md#i-one-generating-function-for-both-contact-maps) |
| 19 | [examples.tex L107](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/examples.tex#L107) | Option | [A direct bound on the strips](REPAIRS.md#i-a-direct-bound-on-the-strips) |
| 19 | [examples.tex L118](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/examples.tex#L118), [examples.tex L208](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/examples.tex#L208) | Option | [Obtain the strip law from two compact rotations](REPAIRS.md#i-strip-law) |
| 19–20 | [examples.tex L62](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/examples.tex#L62), [threshold.tex L17](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/threshold.tex#L17) | Option | [Detect rows without primitives](REPAIRS.md#i-detect-rows-without-primitives) |
| 20 | [threshold.tex L229](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/threshold.tex#L229), [threshold.tex L242](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/threshold.tex#L242) | Linked | [Geometric scales and half-period cancellation](REPAIRS.md#i-geometric-scales-and-half-period-cancellation) |
| 21 | [ambiguity.tex L129](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/ambiguity.tex#L129) | Option | [Estimate the pairing on the entire preimage of the kernel](REPAIRS.md#i-kernel-pair) |
| 21 | [ambiguity.tex L201](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/ambiguity.tex#L201) | Option | [Choose cuts on the dual space](REPAIRS.md#i-choose-cuts-on-the-dual-space) |

### Paper II

| Section | TeX source | Action | Note |
| --- | --- | --- | --- |
| 1 | [II introduction.tex L45](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/introduction.tex#L45) | Background | [The free example and the Engel shear](REPAIRS.md#ii-the-free-example-and-the-engel-shear) |
| 2 | [reduction.tex L2](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L2) | Background | [Which reductions can be read separately](REPAIRS.md#ii-which-reductions-can-be-read-separately) |
| 2 | [reduction.tex L223](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L223) | Clarify [text](revisions/paper-ii.patch#L19) | [Integration on the generator lines](REPAIRS.md#ii-integration) |
| 2 | [reduction.tex L215](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L215) | Background | [Differentiability and preservation of null sets](REPAIRS.md#ii-differentiability-and-preservation-of-null-sets) |
| 2 | [reduction.tex L346](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L346) | Option | [Iteration at a fixed base](REPAIRS.md#ii-iteration-at-a-fixed-base) |
| 2 | [reduction.tex L344](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L344) | Option | [Test invariant coordinates against a vector](REPAIRS.md#ii-test-invariant-coordinates-against-a-vector) |
| 2 | [reduction.tex L370](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L370) | Option | [Horizontal integration from Baire's theorem](REPAIRS.md#ii-horizontal-integration-from-baire-s-theorem) |
| 2 | [reduction.tex L284](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L284) | Option | [One argument for the translation parameters](REPAIRS.md#ii-one-argument-for-the-translation-parameters) |
| 2 | [reduction.tex L403](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L403) | Option | [Choice of the first invariant space](REPAIRS.md#ii-choice-of-the-first-invariant-space) |
| 2 | [reduction.tex L403](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L403) | Clarify [text](revisions/paper-ii.patch#L43) | [Growth and lifting at the end of the reduction](REPAIRS.md#ii-growth-and-lifting-at-the-end-of-the-reduction) |
| 2 | [reduction.tex L61](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L61) | Option | [Induction retaining the character hypothesis](REPAIRS.md#ii-induction-retaining-the-character-hypothesis) |
| 2 | [reduction.tex L403](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L403) | Option | [A global proof using word identities](REPAIRS.md#ii-a-global-proof-using-word-identities) |
| 2 | [reduction.tex L61](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L61), [reduction.tex L108](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L108) | Option | [Algebraic dual of the two test systems](REPAIRS.md#ii-algebraic-dual-of-the-two-test-systems) |
| 2 | [reduction.tex L108](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L108) | Option | [Order of differentiation and endpoint limits](REPAIRS.md#ii-order-of-differentiation-and-endpoint-limits) |
| 3 | [reduction.tex L516](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L516), [reduction.tex L558](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L558), [II introduction.tex L149](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/introduction.tex#L149) | Option **(used)** | [One proof of the two divergence identities](REPAIRS.md#ii-divergence) |
| 3, 16 | [reduction.tex L603](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L603), [leaves.tex L108](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/leaves.tex#L108) | Option | [Use the signed volume integral for the two degree arguments](REPAIRS.md#ii-degree) |
| 3 | [reduction.tex L653](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L653) | Option | [Use a single target translation](REPAIRS.md#ii-use-a-single-target-translation) |
| 3 | [reduction.tex L808](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L808) | Option | [Prove decay with finitely many moments](REPAIRS.md#ii-prove-decay-with-finitely-many-moments) |
| 4 | [reduction.tex L1013](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1013) | Option | [Chart identity by a limit](REPAIRS.md#ii-chart-identity-by-a-limit) |
| 4 | [reduction.tex L1116](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1116) | Option | [Reduce the two coefficient tests](REPAIRS.md#ii-reduce-the-two-coefficient-tests) |
| 4 | [reduction.tex L1295](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1295) | Clarify [text](revisions/paper-ii.patch#L62) | [The relative interior and the retraction](REPAIRS.md#ii-the-relative-interior-and-the-retraction) |
| 5 | [reduction.tex L1350](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1350) | Option | [Recognise a coset assignment](REPAIRS.md#ii-recognise-a-coset-assignment) |
| 5 | [reduction.tex L1420](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1420) | Option | [Parity from the dimensions of word spaces](REPAIRS.md#ii-parity-from-the-dimensions-of-word-spaces) |
| 5 | [reduction.tex L1512](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1512) | Option | [One estimate for both components](REPAIRS.md#ii-one-estimate-for-both-components) |
| 5 | [reduction.tex L1563](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1563) | Option | [Volume forms from the grading](REPAIRS.md#ii-volume-forms-from-the-grading) |
| 5 | [reduction.tex L1563](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1563) | Option | [Apply recognition twice](REPAIRS.md#ii-apply-recognition-twice) |
| 5 | [reduction.tex L1679](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1679) | Option | [Use the two-test formula for relations](REPAIRS.md#ii-use-the-two-test-formula-for-relations) |
| 5 | [reduction.tex L1721](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1721) | Option | [Use the full-rank pieces on leaves](REPAIRS.md#ii-use-the-full-rank-pieces-on-leaves) |
| 5 | [reduction.tex L1799](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1799) | Clarify [text](revisions/paper-ii.patch#L84) | [Tests on leaves and detection of an event](REPAIRS.md#ii-tests-on-leaves-and-detection-of-an-event) |
| 5 | [reduction.tex L1849](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1849) | Option | [One exposing direction](REPAIRS.md#ii-one-exposing-direction) |
| 6 | [metric.tex L8](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/metric.tex#L8) | Option | [An adapted Euclidean metric](REPAIRS.md#ii-an-adapted-euclidean-metric) |
| 7 | [roots.tex L205](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/roots.tex#L205) | Option **(used)** | [The end of the edge argument](REPAIRS.md#ii-the-end-of-the-edge-argument) |
| 7 | [roots.tex L228](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/roots.tex#L228) | Option **(used)** | [A direct proof of the path lemma](REPAIRS.md#ii-a-direct-proof-of-the-path-lemma) |
| 7 | [roots.tex L137](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/roots.tex#L137) | Option **(used)** | [Choose the complement before the local chart](REPAIRS.md#ii-choose-the-complement-before-the-local-chart) |
| 8 | [branches.tex L104](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/branches.tex#L104) | Option | [Recover moments on compact sets](REPAIRS.md#ii-recover-moments-on-compact-sets) |
| 8 | [branches.tex L169](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/branches.tex#L169) | Option | [Separate the branches](REPAIRS.md#ii-separate-the-branches) |
| 8 | [branches.tex L214](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/branches.tex#L214) | Option | [Extend the identity from one branch](REPAIRS.md#ii-extend-the-identity-from-one-branch) |
| 8 | [branches.tex L275](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/branches.tex#L275) | Option | [Compare the planes on a lifted line](REPAIRS.md#ii-compare-the-planes-on-a-lifted-line) |
| 8 | [branches.tex L321](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/branches.tex#L321) | Option | [Retain one branch at each step](REPAIRS.md#ii-retain-one-branch-at-each-step) |
| 9 | [flux.tex L22](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/flux.tex#L22) | Option | [Flux along inverse lines](REPAIRS.md#ii-flux-along-inverse-lines) |
| 9 | [flux.tex L186](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/flux.tex#L186) | Option | [Separate the two sets of parameters](REPAIRS.md#ii-separate-the-two-sets-of-parameters) |
| 10 | [highest.tex L30](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/highest.tex#L30) | Option | [Separate finite fibres with a countable family](REPAIRS.md#ii-separate-finite-fibres-with-a-countable-family) |
| 10 | [highest.tex L85](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/highest.tex#L85) | Option | [Detect a complex plane directly](REPAIRS.md#ii-detect-a-complex-plane-directly) |
| 10 | [highest.tex L157](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/highest.tex#L157) | Option | [The conjugate on the highest plane](REPAIRS.md#ii-the-conjugate-on-the-highest-plane) |
| 11 | [multiple.tex L21](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L21) | Option | [Read membership from the smaller differential](REPAIRS.md#ii-read-membership-from-the-smaller-differential) |
| 11 | [multiple.tex L66](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L66) | Option | [Local density and projection](REPAIRS.md#ii-local-density-and-projection) |
| 11 | [multiple.tex L192](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L192) | Option | [A common test on a wall](REPAIRS.md#ii-a-common-test-on-a-wall) |
| 11 | [multiple.tex L321](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L321), [multiple.tex L417](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L417), [reduction.tex L1308](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1308) | Option | [A real proof of the stabiliser step](REPAIRS.md#ii-a-real-proof-of-the-stabiliser-step) |
| 12 | [multiple.tex L499](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L499) | Option | [The dimension columns from Clifford relations](REPAIRS.md#ii-the-dimension-columns-from-clifford-relations) |
| 12 | [multiple.tex L603](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L603) | Option | [The mark and the sum of squares](REPAIRS.md#ii-the-mark-and-the-sum-of-squares) |
| 12 | [multiple.tex L486](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L486) | Option | [Spectrum of the rotation operator](REPAIRS.md#ii-spectrum-of-the-rotation-operator) |
| 12 | [multiple.tex L561](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L561) | Option | [Connected rotations and orientation](REPAIRS.md#ii-connected-rotations-and-orientation) |
| 12 | [multiple.tex L569](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L569), [split.tex L986](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L986) | Option | [Treat the two boundary terms together](REPAIRS.md#ii-treat-the-two-boundary-terms-together) |
| 12 | [multiple.tex L603](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L603) | Option | [A discrete final cut](REPAIRS.md#ii-a-discrete-final-cut) |
| 12 | [multiple.tex L603](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiple.tex#L603) | Option | [The final two alternatives](REPAIRS.md#ii-the-final-two-alternatives) |
| 13 | [split.tex L48](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L48) | Option | [Reflect strings with finite powers](REPAIRS.md#ii-reflect-strings-with-finite-powers) |
| 13 | [split.tex L48](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L48) | Option | [The graph proof of the presentation](REPAIRS.md#ii-the-graph-proof-of-the-presentation) |
| 13 | [split.tex L16](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L16), [split.tex L37](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L37) | Correct [text](revisions/statements.patch#L3) | [Require finite-dimensional generators](REPAIRS.md#split-root) |
| 13 | [split.tex L105](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L105) | Option | [Injectivity in the two orthogonal models](REPAIRS.md#ii-injectivity-in-the-two-orthogonal-models) |
| 13 | [split.tex L105](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L105) | Option | [Separate fixed vectors by invariant functionals](REPAIRS.md#ii-separate-fixed-vectors-by-invariant-functionals) |
| 13 | [split.tex L105](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L105) | Option | [Normalise the additional pair](REPAIRS.md#ii-normalise-the-additional-pair) |
| 13 | [split.tex L105](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L105) | Option | [Elementary irreducibility for the trace-free module](REPAIRS.md#ii-elementary-irreducibility-for-the-trace-free-module) |
| 13 | [split.tex L105](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L105) | Option | [Real irreducibility in low dimension](REPAIRS.md#ii-real-irreducibility-in-low-dimension) |
| 14 | [split.tex L265](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L265) | Option | [A pointwise Laplacian and the fixed line](REPAIRS.md#ii-a-pointwise-laplacian-and-the-fixed-line) |
| 14 | [split.tex L323](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L323) | Option | [Test non-vanishing of the cycle](REPAIRS.md#ii-test-non-vanishing-of-the-cycle) |
| 14 | [split.tex L352](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L352), [split.tex L414](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L414) | Option | [Identify both horizontal representations](REPAIRS.md#ii-identify-both-horizontal-representations) |
| 14 | [split.tex L352](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L352), [split.tex L414](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L414), [split.tex L356](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L356), [split.tex L420](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L420) | Option | [One four-form for the quadratic and quartic tests](REPAIRS.md#ii-one-four-form-for-the-quadratic-and-quartic-tests) |
| 14 | [split.tex L486](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L486) | Clarify [text](revisions/paper-ii.patch#L116) | [Measurable weights on the enlarged plane](REPAIRS.md#ii-measurable-weights-on-the-enlarged-plane) |
| 14 | [split.tex L609](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L609) | Option | [Parity and the last reduced root](REPAIRS.md#ii-parity-and-the-last-reduced-root) |
| 15 | [split.tex L716](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L716) | Correct [text](revisions/statements.patch#L8) | [Exclude the class of the unit in degree zero](REPAIRS.md#split-sign) |
| 15 | [split.tex L751](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L751) | Option | [Compare the marked nodes first](REPAIRS.md#ii-compare-the-marked-nodes-first) |
| 15 | [split.tex L776](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L776) | Option | [Compare the orthogonal vector faces](REPAIRS.md#ii-compare-the-orthogonal-vector-faces) |
| 15 | [split.tex L804](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L804), [split.tex L843](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L843) | Option | [Bound the path at the first multiple bond](REPAIRS.md#ii-path-determinants) |
| 15 | [split.tex L776](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L776) | Option | [Invariant alternating forms in the five rows](REPAIRS.md#ii-invariant-alternating-forms-in-the-five-rows) |
| 15 | [split.tex L916](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L916) | Option | [The positive volume and the raising operators](REPAIRS.md#ii-the-positive-volume-and-the-raising-operators) |
| 16 | [leaves.tex L179](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/leaves.tex#L179) | Option | [Choose one translate using signed support](REPAIRS.md#ii-choose-one-translate-using-signed-support) |
| 17 | [commuting-pair.tex L153](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/commuting-pair.tex#L153), [commuting-pair.tex L101](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/commuting-pair.tex#L101), [commuting-pair.tex L215](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/commuting-pair.tex#L215), [II introduction.tex L313](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/introduction.tex#L313) | Option **(used)** | [Finite differences in place of fixed support](REPAIRS.md#ii-differences) |
| 18 | [walls.tex L55](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/walls.tex#L55) | Option | [Select a scalar atom before the simultaneous level](REPAIRS.md#ii-select-a-scalar-atom-before-the-simultaneous-level) |
| 18 | [walls.tex L130](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/walls.tex#L130), [walls.tex L218](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/walls.tex#L218) | Option | [Select the second coordinate modulo the unused brackets](REPAIRS.md#ii-discard-second) |
| 19, 22 | [multiplicity.tex L13](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiplicity.tex#L13), [matrix-images.tex L29](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/matrix-images.tex#L29), [II introduction.tex L387](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/introduction.tex#L387), [split.tex L843](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L843) | Linked | [Make the three shared wall estimates explicit](REPAIRS.md#ii-shared-walls) |
| 20–21 | [II introduction.tex L332](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/introduction.tex#L332), [symboltest.tex L43](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/symboltest.tex#L43), [loss.tex L18](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/loss.tex#L18) | Clarify [text](revisions/paper-ii.patch#L3) | [Compatible chambers and the action on the dual](REPAIRS.md#ii-chambers) |
| 20 | [symboltest.tex L137](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/symboltest.tex#L137) | Option | [Maximise a single weight in the character kernel](REPAIRS.md#ii-raise-character) |
| 20 | [symboltest.tex L167](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/symboltest.tex#L167) | Option | [Restrict the twisted equation directly to cycles](REPAIRS.md#ii-restrict-cycle) |
| 21 | [loss.tex L46](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/loss.tex#L46), [loss.tex L72](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/loss.tex#L72) | Option | [Lift cycles by contraction with the highest covector](REPAIRS.md#ii-cap-lift) |
| 22 | [matrix-images.tex L29](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/matrix-images.tex#L29), [matrix-images.tex L135](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/matrix-images.tex#L135) | Linked | [Exclude the extra rows and use explicit matrices](REPAIRS.md#ii-extra-rows) |
| 23 | [rankone.tex L30](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/rankone.tex#L30), [rankone.tex L52](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/rankone.tex#L52) | Option | [Use a triangular operator in the exterior calculation](REPAIRS.md#ii-triangular-exterior) |
| 23 | [rankone.tex L115](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/rankone.tex#L115) | Option | [Keep a fixed basis in the quadratic calculation](REPAIRS.md#ii-quadratic-response) |
| 23 | [rankone.tex L178](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/rankone.tex#L178) | Option | [Dispose of the odd string by Jacobi](REPAIRS.md#ii-odd-string) |
| 24 | [double.tex L14](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/double.tex#L14), [double.tex L42](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/double.tex#L42) | Linked | [Reach the even cases directly from the two strings](REPAIRS.md#ii-double-mark) |
| 23–24 | [rankone.tex L190](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/rankone.tex#L190), [double.tex L63](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/double.tex#L63) | Option | [One proof for mark four](REPAIRS.md#ii-one-proof-for-mark-four) |
| 23–24 | [rankone.tex L237](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/rankone.tex#L237), [double.tex L14](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/double.tex#L14) | Option | [One target for larger even marks](REPAIRS.md#ii-one-target-for-larger-even-marks) |
