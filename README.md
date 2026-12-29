# Geometry of nilpotent Lie groups

**Roman Sauer** · [Lean 4](lean-toolchain) · [Mathlib](lake-manifest.json) · [Apache 2.0](LICENSE)

How much of a nilpotent Lie group can one recover from its metric? The
[two manuscripts](https://github.com/hydeparksa/qi-nilpotent-current/blob/d8ea7edeccad298490a2009330ca567d6ae23d1d/final-paper/README.md)
ask this at two different scales. Paper I asks whether a quasi-isometry
determines the group up to isomorphism. Paper II asks when the metric
determines the form of **every** bilipschitz self-map. Its first proof
supplies a rigidity theorem used in Paper I.

All three proofs use only Lean's standard logical axioms. The [verification record](VERIFICATION.md) gives the checks and their scope.

| Result | Statement | Proof entry point |
| --- | --- | --- |
| I · Quasi-isometric classification | [`classification`](Challenge.lean#L38) | [`Main.classification`](QINilpotent/PaperI/SimplyConnected/Classification.lean#L31) |
| II · Global affinity by volume comparison | [`affinityFirst`](Challenge.lean#L127) | [`Main.first`](QINilpotent/PaperII/SimplyConnected/First.lean) |
| II · Global affinity by defining relations | [`affinitySecond`](Challenge.lean#L133) | [`Main.second`](QINilpotent/PaperII/SimplyConnected/Second.lean) |

## Start here, even without Lean

Open [Challenge.lean](Challenge.lean) in your browser. It contains all three
statements. The proof library is separate. You need no access to the
manuscript repository to read the statements or verify the proofs.

### Paper I · Quasi-isometric classification

Two simply connected nilpotent real Lie groups with left-invariant
Riemannian distances are **quasi-isometric if and only if they are
isomorphic as Lie groups**.

The first theorem in [Challenge.lean](Challenge.lean#L38) spells out
both sides. On the left, a map $f$ satisfies

$$
 K^{-1}d(x,y)-c\le d(f(x),f(y))\le Kd(x,y)+c
$$

for all $x,y$, and every point of the target lies within distance $R$ of
its image. The constants satisfy $K\ge1$ and $c,R\ge0$. On the right,
`G ≃* H` denotes a group isomorphism. The next two conditions require
smoothness of the isomorphism and its inverse. Each side has its own
existential quantifier. There is no claim that the given quasi-isometry
stays at bounded distance from an isomorphism.

### Paper II · Global affinity

Let $G$ be a simply connected Carnot group. Choose any norm on its first
layer $V_1$ and use the associated horizontal length distance. Suppose that

$$
\{v\in V_1 : [v,V_2]=0\}=\{0\}.
$$

Then **every bilipschitz embedding** $F\colon G\to G$ **is affine**. More
precisely, $F(g)=F(1)U(g)$ for a graded Lie group automorphism $U$. In
particular, $F$ is onto.

Here is how to recognise that statement in the file.

1. `Stratification` describes the grading. Lean counts from zero, so
   `W 0` is the horizontal layer and `W 1` is the second layer. The map
   `j` identifies the normed space `V` with the horizontal layer.
2. `HorizontalArc` and `cc` define the distance by taking the infimum of
   horizontal lengths. The two inequalities in `Bilipschitz` concern
   distances between pairs of points. There is no surjectivity hypothesis.
3. At the end of the file, `hs` is the displayed bracket condition.
   Read `∀` as “for every”, `∃` as “there exists” and `→` as “implies”.
   The conclusion `Rigid` quantifies over all such maps. Unfold `Affine`
   to see the formula for $F$, the smooth inverse of $U$ and the action
   of its differential on every layer.

[Solution.lean](Solution.lean) points from all three statements to the actual
proofs. The three `sorry` placeholders in the separate challenge are deliberate.
The solution imports only the proof library. Comparator compares the two
environments and checks the proofs against the challenge.

## A guide to the proofs

Both papers work with finite-dimensional real Lie groups. The project proves
the [existence of global exponential coordinates](QINilpotent/Common/ManifoldLift/Theorem.lean)
and the [comparison of Lie brackets](QINilpotent/Common/ManifoldBracket/Comparison.lean).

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
takes nilpotence of the tangent Lie algebras as hypothesis. The reverse implication is proved independently.

The forward proof passes from a single quasi-isometry to a
[smooth ergodic hull](QINilpotent/PaperI/TangentHull/Existence.lean).
On its compact range, [pointwise convergence](QINilpotent/PaperI/HullClosure/Jets.lean)
is equivalent to smooth convergence on compact sets.
[Marked rigidity](QINilpotent/PaperI/TangentHull/Theorem.lean) gives a Lie algebra
isomorphism for the prescribed scalar cuts and the prescribed common extension
of the limit. The [least discrepancy ideal](QINilpotent/PaperI/TangentHull/Ideal.lean)
is characterised among gauges with weak action derivatives. Its third term is
central and the fourth vanishes. The proof uses the first route through Paper II.

Two steps in this argument give control of a time derivative only in
combination with a sum of squares. [Lemma 3.4 of Paper I](https://github.com/hydeparksa/qi-nilpotent-current/blob/d8ea7edeccad298490a2009330ca567d6ae23d1d/final-paper/rigidity/estimates.tex#L329)
and the Lean proofs of both applications use the same [direct argument](HEAT-ESTIMATE.md).
Testing a time increment against a local average reduces the problem to
a shorter time interval. Cancellation of moments then lets us iterate
the estimate on nested balls. In Lean, start with
[`trace_on_list`](QINilpotent/PaperI/EstimateEnergy/Potentials.lean#L30)
for the trace in §11 and
[`drift_on_list`](QINilpotent/PaperI/EstimateEnergy/Potentials.lean#L45)
for the equation with a random drift in §14.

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
track 136 labelled results in the [audited revision](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/README.md)
(`bb97c54`). The 29 December revision of Paper II adds four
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
The optional Paper I reading copy (`output/pdf/qi-rigidity-review.pdf`) and
Paper II reading copy (`output/pdf/carnot-affinity-review.pdf`) show the
initial proposals against the 26 December text, before further simplification.

The [revised §3.4](https://github.com/hydeparksa/qi-nilpotent-current/blob/d8ea7edeccad298490a2009330ca567d6ae23d1d/final-paper/rigidity/estimates.tex#L319)
of Paper I replaces the general inversion lemma and its corollary with
the direct estimate above. The [closing remark](https://github.com/hydeparksa/qi-nilpotent-current/blob/d8ea7edeccad298490a2009330ca567d6ae23d1d/final-paper/rigidity/estimates.tex#L604)
mentions Fischer and Ruzhansky's heat kernel theorem as an alternative.
The [register](EXTERNAL_RESULTS.md) lists the supplementary Lean results
that still assume this theorem. The project does not prove the general
heat kernel theorem. None of the three main proofs depends on it.

## Reproducing the checks

### Building the library and auditing the statements

Use [Elan](https://lean-lang.org/install/manual/) and run these commands from this directory.
The toolchain file selects Lean 4.37.1 and the manifest fixes Mathlib and its dependencies.

```sh
lake exe cache get
python3 check.py
```

The cache command is for first setup. For an ordinary rebuild use `lake build`.
The standalone audit uses the frozen statement labels and line numbers in
`inventory.json`. To check these against the TeX files, including source
hashes, citations and revision links, use the [audited revision `bb97c54`](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/README.md).
The later revision `d8ea7ed` changes the statements in §3.4 and will
therefore fail this historical comparison.

```sh
export QI_PAPERS=/absolute/path/to/Qi-nilpotent-current/final-paper
python3 check.py
```

The optional historical preview also uses this variable and requires the
manuscript repository's Git history. Access to that repository is unnecessary
for the Lean build and standalone audit.

The verification script builds the root module and the solution.
It checks that each label occurs exactly once in the audit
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
classification and marked rigidity use the first proof. Their proof terms
must reach the direct estimates through the trace argument of §11 and
the equation with drift in §14. The audit rejects a dependence on any
theorem with a heat kernel premise. Further checks trace the least discrepancy ideal to the weak
gauge formulation, the moving theorem to the comparison of smoothings
and the construction of the hull to the comparison of topologies.
Neither the hull construction nor the positive threshold estimate
depends on the heat input.

For additional checks run

```sh
python3 check.py --list-heat
python3 check.py --replay
```

The first lists supplementary theorems with an explicit heat hypothesis.
An axiom check alone would miss such a premise.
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

### Inspecting the results in Lean

With the Lean extension for VS Code, open the repository folder and
then [Solution.lean](Solution.lean). Follow a theorem name with **Go to
Definition** to read the next step. To inspect the exported results
yourself, open a fresh Lean file in the project after the build and enter

```lean
import Solution

#check NilpotentGeometry.classification
#print axioms NilpotentGeometry.classification
#print axioms NilpotentGeometry.affinityFirst
#print axioms NilpotentGeometry.affinitySecond
```

The first command after the import shows the full classification statement.
The three axiom reports should each contain exactly `propext`,
`Classical.choice` and `Quot.sound`.

### Checking the three main proofs with Comparator

After the first build, run the following in a POSIX shell with the
[Lean Comparator](https://github.com/leanprover/comparator) tools installed.

```sh
lake build Solution
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --json
```

The theorem names are `NilpotentGeometry.classification`,
`NilpotentGeometry.affinityFirst` and
`NilpotentGeometry.affinitySecond`. The [configuration](comparator.json)
requests Lean and NanoDa. [formalization.yaml](formalization.yaml) records
the mathematical sources, authorship, automation and scope of the comparison.
The [Palomar submission guide](https://palomar-registry.org/how-to-submit)
describes the separate registry checks. Local verification does not
constitute registration.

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

## Authorship and licence

Roman Sauer directed the research and maintains this project. OpenAI Codex
agents contributed to the mathematics, formalisation, review and verification
tools. Claude suggested revisions to the manuscript exposition. Details and
limitations of this record appear in [formalization.yaml](formalization.yaml).
The project is distributed under the [Apache License 2.0](LICENSE).
