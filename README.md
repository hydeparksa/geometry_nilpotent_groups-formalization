# Formalisation of nilpotent rigidity

This Lean project accompanies the [two research drafts](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/README.md).
Start with the three entry points below. The underlying groups are finite-dimensional
real Lie groups. The [existence of global exponential coordinates](QINilpotent/Common/ManifoldLift/Theorem.lean)
and the [comparison of Lie brackets](QINilpotent/Common/ManifoldBracket/Comparison.lean)
are proved in the project.

### Paper I

In [Main.classification_on_groups](QINilpotent/PaperI/AuditHypotheses/Theorem.lean)
the only geometric data are the two smooth, simply connected nilpotent Lie
groups. The proof constructs left-invariant Riemannian distances on the
given manifolds. The [comparison of distances](QINilpotent/PaperI/AuditHypotheses/Comparison.lean)
shows that the choice makes no difference, even for an individual map.
When the distances are already given,
[Main.classification](QINilpotent/PaperI/SimplyConnected/Classification.lean)
says that two simply connected nilpotent Lie groups with left-invariant Riemannian
distances are quasi-isometric if and only if they are smoothly isomorphic as
Lie groups. [Main.lie_classification](QINilpotent/PaperI/SimplyConnected/Lie.lean)
takes nilpotence of the tangent Lie algebras as hypothesis. All these formulations
retain **one explicit external hypothesis**, the [heat kernel theorem of Fischer
and Ruzhansky](EXTERNAL_RESULTS.md). The reverse implication is proved independently. The [normalisation lemma](QINilpotent/PaperI/HeatHaar/Theorem.lean) reduces the heat input to non-trivial groups with Lebesgue measure in an adapted basis.

The forward proof passes from a single quasi-isometry to a
[smooth ergodic hull](QINilpotent/PaperI/TangentHull/Existence.lean).
On its compact range, [pointwise convergence](QINilpotent/PaperI/HullClosure/Jets.lean)
is equivalent to smooth convergence on compact sets.
[Marked rigidity](QINilpotent/PaperI/TangentHull/Theorem.lean) gives a Lie algebra
isomorphism for the prescribed scalar cuts and the prescribed common extension
of the limit. The [least discrepancy ideal](QINilpotent/PaperI/TangentHull/Ideal.lean)
is characterised among gauges with weak action derivatives. Its third term is
central and the fourth vanishes. The proof uses the first route through Paper II.

The [theorem on moving basepoints](QINilpotent/PaperI/TangentMoving/Theorem.lean)
gives a lift on a quotient detected by actual triple brackets. A
[prescribed limiting law](QINilpotent/PaperI/MovingChange/Manifold.lean)
gives a full lift when almost every component agrees on the common kernel.
This criterion is [independent of the smoothing](QINilpotent/PaperI/MovingChange/Agreement.lean)
along a common subsequence.

The [threshold estimate](QINilpotent/PaperI/TangentThreshold/Theorem.lean)
gives convergence of the second markings in operator norm for all common cuts
when the growth integral is finite.
[Heisenberg examples](QINilpotent/PaperI/AuditManifold/Threshold.lean) give
sharpness when the integral diverges. The
[simultaneous lift](QINilpotent/PaperI/AuditTangentChoice/Extension.lean)
works on all attained quotients. The [affine description](QINilpotent/PaperI/AuditTangentChoice/Theorem.lean)
of a finite tuple uses one increasing sequence of cuts.

### Paper II

[Main.first](QINilpotent/PaperII/SimplyConnected/First.lean) and
[Main.second](QINilpotent/PaperII/SimplyConnected/Second.lean) have the same statement.
For a simply connected group with a stratified Lie algebra, suppose that the
only horizontal vector commuting with the entire second layer is zero.
Every bilipschitz self-embedding for the intrinsic horizontal length distance
is a graded automorphism followed by a left translation. Surjectivity follows.
Neither proof takes an external hypothesis.

Both routes pass through the [stratified exponential model](QINilpotent/PaperII/Carnot/Stratification.lean).
The [first](QINilpotent/PaperII/FirstProof/Global.lean) uses the volume comparisons.
The [second](QINilpotent/PaperII/SecondProof/Global.lean) uses relations and
matrix images. The proofs share reductions, including the argument that
produces a short list of diagrams. This includes the Heisenberg volume
in the [preliminary symplectic case](QINilpotent/PaperII/SymplecticAction/Five.lean).
They supply the wall estimates [separately](QINilpotent/PaperII/AuditWalls/Short.lean).

### Scope

The [Paper I audit](AUDIT-PAPER-I.md) and [Paper II audit](AUDIT-PAPER-II.md)
track 136 labelled results. The 29 December revision of Paper II adds four
entries. Three assemble existing Lean results and one links the applications
of the general Gauss map criterion to the formal proofs. The second audit records
two qualifications on the auxiliary results `split:root` and `split:sign`. Both
are satisfied in the applications. A Lean proof checks its stated hypotheses
and conclusion. Matching these to the intended mathematical assertions is
a separate part of the review. The [TeX revision guide](TEX-EDITS.md) indexes
the [proof changes](REPAIRS.md) by source location and links each proposed
passage to its mathematical justification. The [two statement changes](revisions/statements.patch)
are separate from the proposed clarifications in [Paper I](revisions/paper-i.patch)
and [Paper II](revisions/paper-ii.patch). The revised manuscripts incorporate all three sets of changes.
The Paper I reading copy (`output/pdf/qi-rigidity-review.pdf`) and
Paper II reading copy (`output/pdf/carnot-affinity-review.pdf`) show the
initial proposals against the 26 December text, before further simplification.

## Reproducing the checks

Use [Elan](https://lean-lang.org/install/manual/) and run these commands from this directory.
The toolchain file selects Lean 4.37.1 and the manifest fixes Mathlib and its dependencies.

```sh
lake exe cache get
python3 check.py
```

The cache command is for first setup. For an ordinary rebuild use `lake build`.
The standalone audit uses the frozen statement labels and line numbers in
`inventory.json`. To compare them, the source hashes, citations and revision
links against the actual TeX files, use a checkout of the linked manuscript
revision (bb97c54) and run

```sh
export QI_PAPERS=/absolute/path/to/Qi-nilpotent-current/final-paper
python3 check.py
```

The optional historical preview also uses this variable and requires the
manuscript repository's Git history. Access to that repository is unnecessary
for the Lean build and standalone audit.

The verification script builds the root
module. It also checks that each label occurs exactly once in the audit
for its paper, that its TeX source link points to the label and that each
theorem link in the tables points to a public Lean theorem in the named
module. The status column identifies rows citing a theorem with the external
input and distinguishes derived statements from applications. The script checks these
marks. It checks that the guide indexes each manuscript note and each
proposed edit once. [Verify.lean](Verify.lean) inspects Lean's compiled declaration tables,
including private declarations and automatically generated helpers. When a
name occurs more than once, its complete declarations must agree. The allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`. The script compares the
actual imports with the source tree and checks that neither proof imports the
other proof's conclusion. It also checks that the second proof does not import
the volume comparison on the final five diagrams. The check of actual proof terms traces references in
both types and bodies. It compares the types of the two affinity theorems
for equality. It checks that the first proof uses its volume argument and
the second uses its own wall estimates and relation descent. Both the
classification and marked rigidity use the first proof and the heat input
via the trace estimates of §11 and inversion of the equation with drift in
§14. Further checks trace the least discrepancy ideal to the weak
gauge formulation, the moving theorem to the comparison of smoothings
and the construction of the hull to the comparison of topologies.
Neither the hull construction nor the positive threshold estimate
depends on the heat input.

For additional checks run

```sh
python3 check.py --list-heat
python3 check.py --replay
```

The first lists theorem types that mention the heat hypothesis explicitly.
The ordinary check compares the list with the [register](EXTERNAL_RESULTS.md)
and verifies that every project declaration using such a theorem displays
the same input in its type.
The second uses [Lean's kernel replay](Replay.lean) to check the project's
logical declarations and the transitive closure of their library dependencies
in a fresh environment. This is slower and uses more memory than an incremental
build. The separate axiom check still covers private declarations and
compiler-generated helpers. The compiler's indexing primitives and partial
recursive code are outside the kernel replay. The check rejects any dependency
of a logical declaration on such code.

## Reading the sources

* [Verification record](VERIFICATION.md)
* [Detailed proof guide](PROGRESS.md)
* [Paper I statement audit](AUDIT-PAPER-I.md)
* [Paper II statement audit](AUDIT-PAPER-II.md)
* [External theorem policy and register](EXTERNAL_RESULTS.md)
* [TeX revision guide](TEX-EDITS.md)
* [Manuscript repairs](REPAIRS.md)
* [Frozen labels and citations](inventory.json)
* [Mathematical dependencies](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/review/dependencies.md)

The common algebra lives in `QINilpotent/Common`. Paper II shares its initial
reductions between both proofs. Theorems A and B now supply
[Paper I's Input 8.1](QINilpotent/PaperI/Cones/Input.lean). No Paper II module may depend on Paper I.
The project uses the manuscript labels in source comments. Paper I §17 is
also a useful entry point for readers interested in the role of the common
linear extension.
