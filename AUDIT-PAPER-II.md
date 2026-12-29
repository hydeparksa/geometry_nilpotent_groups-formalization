# Paper II · Statement audit

Both proofs establish the [main theorem](../final-paper/affinity/introduction.tex#L30) for
a finite-dimensional, simply connected real Lie group. [Hausdorffness](QINilpotent/Common/ManifoldLift/Theorem.lean#L14)
follows from the charts and the group structure. The proofs use the
same [stratification](QINilpotent/PaperII/AuditManifold/Stratification.lean#L17)
of its tangent Lie algebra. The index starts at zero, so `W 1` is the second
layer. The step parameter is an upper bound. In a non-trivial group the
centraliser hypothesis already forces step at least three. Neither proof
requires an external theorem as an additional hypothesis.

The [conclusion](QINilpotent/PaperII/AuditManifold/Horizontal.lean#L47)
quantifies over arbitrary functions satisfying the
[two Lipschitz bounds](QINilpotent/PaperII/AuditManifold/Horizontal.lean#L33).
[Surjectivity](QINilpotent/PaperII/AuditOnto/Embedding.lean) follows in the proof.
The map is a left translate of a smooth group automorphism whose differential
preserves the bracket and each layer. The proofs construct
[global exponential coordinates](QINilpotent/Common/ManifoldLift/Theorem.lean)
and identify the [tangent bracket](QINilpotent/Common/ManifoldBracket/Comparison.lean).
The [distance](QINilpotent/PaperII/AuditManifold/Horizontal.lean#L28)
is the infimum of lengths of absolutely continuous horizontal curves.
It [induces the original topology](QINilpotent/PaperII/AuditLength/Theorem.lean#L61).
The [norm comparison](QINilpotent/PaperII/AuditLength/Theorem.lean#L71)
also shows that the choice of horizontal norm does not affect the test.

## Checks beyond the numbered statements

* The [first projection](QINilpotent/PaperII/AuditProjection/Theorem.lean#L51)
  is onto and has kernel the commutator subgroup. The
  [complex adjoint rank estimate](QINilpotent/PaperII/AuditRank/Theorem.lean#L20)
  uses the actual complexification of the tangent Lie algebra.
* The [free group on two generators of step three](QINilpotent/PaperII/AuditExamples/Free.lean)
  has the required universal property and two independent top brackets.
  Its [direct square](QINilpotent/PaperII/AuditExamples/Theorem.lean)
  satisfies the same centraliser test despite commuting cross pairs.
  The [Engel quotient](QINilpotent/PaperII/AuditExamples/Quotient.lean)
  distinguishes the [two kernels](QINilpotent/PaperII/AuditExamples/Kernels.lean).
  An explicit [piecewise shear](QINilpotent/PaperII/AuditExamples/Engel.lean#L31)
  gives a non-affine bilipschitz self-map.
* The [parallel-line estimate](QINilpotent/PaperII/AuditIntro/Parallel.lean)
  is sublinear at both ends, including after a Lipschitz map. The
  [free example](QINilpotent/PaperII/AuditIntro/Separate.lean#L19)
  shows that the separation can be unbounded.
* [Degree](QINilpotent/PaperII/Degree/Invariance.lean#L70) uses the signed
  integral against compactly supported smooth tests. It agrees with the
  [ordinary degree integral of smooth approximations](QINilpotent/PaperII/Degree/Comparison.lean).
  The [projected leaf](QINilpotent/PaperII/AuditDegree/Theorem.lean#L113)
  has degree of absolute value one. Its signed Jacobian pushes forward
  to this signed multiple of Haar measure on every relatively compact
  Borel set. The audit makes no identification with a construction via
  singular homology.
* In the algebraic arguments the [Carnot degree](QINilpotent/PaperII/RankChains/Sector.lean#L33)
  is the sum of the layer indices in the paper. Exterior degree counts
  factors. Thus `Homology.cycles e D n j` has exterior degree `n+1` and
  Carnot degree `j`. The [sign normalisation](QINilpotent/PaperII/RankFixed/Signs.lean#L61)
  for the Euler test uses even Carnot degree.
* In the complex loss argument,
  [cohomology rows](QINilpotent/PaperII/SymbolCohomologyAction/Algebra.lean#L84)
  record the eigenvalue of precomposition. For inverse pullback this
  reverses the weight and the positive system together. Consequently
  [highest rows](QINilpotent/PaperII/SymbolCohomologyAction/Weights.lean#L41)
  kill the negative root operators on chains. The
  [loss coordinates](QINilpotent/PaperII/SymbolCohomologyCriterion/Loss.lean#L70)
  are unchanged. In exterior degree zero the derived algebra acts trivially,
  so the criterion concerns positive degrees. The
  [equivariant Hopf map](QINilpotent/PaperII/SymbolPresentationHopf/Action.lean#L62)
  uses the vector convention on the generating relations.

## Separation of the two proofs

A check of the transitive **declaration dependencies** exposed a call to the
first proof's highest-line theorem through the shared list of diagrams.
The [wall data](QINilpotent/PaperII/AuditWalls/Input.lean#L31) are now explicit.
The first proof obtains them from its own proper-wall and support theorems.
The [second construction](QINilpotent/PaperII/AuditWalls/Short.lean#L32)
uses its proper-face and marking theorems at the
[point of application](QINilpotent/PaperII/ImageFaces/Split.lean#L47).

Tracing the checked declarations from both manifold theorems after this
change confirms that both use the same diagram argument, including the
[exclusion of the symplectic standard face](QINilpotent/PaperII/SymplecticAction/Five.lean).
Its two-step case uses a Heisenberg volume. The second proof avoids the
first proof's moment reduction, highest-line theorem and the comparison
of volumes on the five remaining diagrams (`split:volumes`).
The first avoids the second proof's conjugated translations, relation descent
and matrix images. The [quadratic relation](QINilpotent/PaperII/ShortQuadratic/Theorem.lean#L47)
and the [non-reduced quartic case](QINilpotent/PaperII/ShortCoupling/Theorem.lean#L30)
are among the intermediate steps on the second route. The quartic proof
uses a real trace pairing and a Jacobi identity.

## Qualifications for the manuscript

The revised text makes two hypotheses explicit.
The [enlarged Cartan construction](../final-paper/affinity/split.tex#L13)
takes non-negative integral highest labels, automatic for the finite-dimensional
modules used here. The [sign test](../final-paper/affinity/split.tex#L715)
concerns positive exterior degree. For an empty support the degree-zero
unit would otherwise pass the parity test without giving a growing
coefficient. The applications meet both conditions. Further changes of proof
are recorded in [the repair log](REPAIRS.md).

The [TeX revision guide](TEX-EDITS.md) gives the two minimal edits and indexes the alternative arguments.

## Correspondence with the frozen manuscript

The table covers the 77 Paper II statement labels in the
[inventory](inventory.json). “Verified” refers to the linked Lean statements.
The four results extracted in the 29 December revision have separate entries.
“Derived” links to the Lean steps combined in the paper. “Applications”
identifies the uses of the Gauss map criterion covered by the existing proofs.
The general orbit statement has a direct argument in the manuscript.
The [two qualifications](revisions/statements.patch) are now in the manuscript. The comparison of their mathematical meaning
with the typeset statements is a separate review.

| Manuscript label | Status | Lean declarations | Scope | TeX source |
|---|---|---|---|---|
| `PaperII.aff:main` | Verified | [`QINilpotent.PaperII.Main.first`](QINilpotent/PaperII/SimplyConnected/First.lean#L21) [`QINilpotent.PaperII.Main.second`](QINilpotent/PaperII/SimplyConnected/Second.lean#L21) | Same manifold hypotheses, test and conclusion on both routes. | [introduction.tex L30](../final-paper/affinity/introduction.tex#L30) |
| `PaperII.intro:translation` | Verified | [`QINilpotent.PaperII.Audit.translation`](QINilpotent/PaperII/AuditCharts/Statements.lean#L45) | The leaf carries its intrinsic metric. The quotient uses the kernel internal to the leaf. The conclusion holds at every Pansu point. | [introduction.tex L90](../final-paper/affinity/introduction.tex#L90) |
| `PaperII.intro:energy` | Verified | [`QINilpotent.PaperII.Audit.energy`](QINilpotent/PaperII/AuditCharts/Statements.lean#L35) | The test combination and coercivity constant may depend on the bound for the block and its inverse. | [introduction.tex L209](../final-paper/affinity/introduction.tex#L209) |
| `PaperII.intro:relations` | Verified | [`QINilpotent.PaperII.SymbolComplex.Cohom.Manuscript.intro_relations`](QINilpotent/PaperII/SymbolCohomologyAudit/Minimal.lean#L61) [`QINilpotent.PaperII.SymbolComplex.Cohom.Manuscript.choices`](QINilpotent/PaperII/SymbolCohomologyAudit/Minimal.lean#L47) [`QINilpotent.PaperII.SymbolComplex.Presentation.compare_losses`](QINilpotent/PaperII/SymbolPresentationWords/Theorem.lean#L57) [`QINilpotent.PaperII.SymbolComplex.Presentation.equivariant_generators`](QINilpotent/PaperII/SymbolPresentationSplit/Theorem.lean#L53) | In the normalised minimal example, the complex graded quotient of the defining ideal carries the vector action. Its loss is compared coefficientwise in an adapted absolute chamber. | [introduction.tex L346](../final-paper/affinity/introduction.tex#L346) |
| `PaperII.red:module` | Verified | [`QINilpotent.PaperII.Weak.finite_type`](QINilpotent/PaperII/Polynomial/Criterion.lean#L42) [`QINilpotent.PaperII.Audit.integer_finite_type`](QINilpotent/PaperII/AuditSystems/Integers.lean#L46) | Integer weights of either sign. Polynomial forcing and a uniform degree bound are included. | [reduction.tex L61](../final-paper/affinity/reduction.tex#L61) |
| `PaperII.red:gradient` | Verified | [`QINilpotent.PaperII.Sobolev.projected_gradient`](QINilpotent/PaperII/Sobolev/ProjectedGradient.lean#L55) | The estimate includes weak horizontal derivatives. The forbidden rank is tested over the complex numbers. | [reduction.tex L108](../final-paper/affinity/reduction.tex#L108) |
| `PaperII.prin:liouville` | Derived | [`QINilpotent.PaperII.LinearLaw.rays`](QINilpotent/PaperII/LinearLaw/Rigidity.lean#L26) [`QINilpotent.PaperII.identity_of_polynomial`](QINilpotent/PaperII/Shared/PolynomialRays.lean#L73) | After normalisation at a Pansu point, apply the ray argument to the horizontal displacement and recover the map. | [reduction.tex L192](../final-paper/affinity/reduction.tex#L192) |
| `PaperII.red:normal` | Verified | [`QINilpotent.PaperII.Stratified.scalar`](QINilpotent/PaperII/Carnot/Normal.lean#L53) [`QINilpotent.PaperII.Stratified.normal`](QINilpotent/PaperII/Carnot/Normal.lean#L69) | Includes the scalar statement and equality of images of both families of cosets. | [reduction.tex L223](../final-paper/affinity/reduction.tex#L223) |
| `PaperII.red:shift` | Verified | [`QINilpotent.PaperII.Stratified.comparison`](QINilpotent/PaperII/Carnot/Comparison.lean#L34) | The last kernel suffices here. The first kernel may be non-zero. | [reduction.tex L284](../final-paper/affinity/reduction.tex#L284) |
| `PaperII.red:minimal` | Verified | [`QINilpotent.PaperII.Stratified.minimal_of_failure`](QINilpotent/PaperII/Minimal/Rank.lean#L87) [`QINilpotent.PaperII.MinimalCase.full_irreducible`](QINilpotent/PaperII/Minimal/Rank.lean#L56) | Minimise horizontal dimension with a fixed step bound. Irreducibility here concerns the full group. | [reduction.tex L403](../final-paper/affinity/reduction.tex#L403) |
| `PaperII.red:closed` | Verified | [`QINilpotent.PaperII.Forms.red_closed`](QINilpotent/PaperII/Forms/Target.lean#L56) | One density works for all the indicated cycles and forms. | [reduction.tex L537](../final-paper/affinity/reduction.tex#L537) |
| `PaperII.red:cofactor` | Verified | [`QINilpotent.PaperII.Stratified.red_cofactor`](QINilpotent/PaperII/Cofactor/Conclusion.lean#L27) | The signed Jacobian is on the full algebra. The inverse block acts on the first layer. | [reduction.tex L558](../final-paper/affinity/reduction.tex#L558) |
| `PaperII.red:orientation` | Verified | [`QINilpotent.PaperII.Degree.red_orientation`](QINilpotent/PaperII/Degree/Orientation.lean#L62) | The differential has the degree sign at every Pansu point, and each conjugated translation has degree one. | [reduction.tex L603](../final-paper/affinity/reduction.tex#L603) |
| `PaperII.red:energy` | Verified | [`QINilpotent.PaperII.Decay.red_energy`](QINilpotent/PaperII/Decay/Criterion.lean#L37) | Allows a zero comparison subspace. The exclusion of rank one is complex. | [reduction.tex L620](../final-paper/affinity/reduction.tex#L620) |
| `PaperII.red:normalenergy` | Verified | [`QINilpotent.PaperII.Decay.red_normalenergy`](QINilpotent/PaperII/Decay/Criterion.lean#L41) | The proof needs the coset condition on the blocks of the specified map. | [reduction.tex L876](../final-paper/affinity/reduction.tex#L876) |
| `PaperII.red:roots` | Verified | [`QINilpotent.PaperII.Roots.red_roots`](QINilpotent/PaperII/Roots/Conclusion.lean#L40) | Real trace pairing and the symmetric part of the derived algebra. | [reduction.tex L944](../final-paper/affinity/reduction.tex#L944) |
| `PaperII.red:orbit` | Verified | [`QINilpotent.PaperII.Orbit.red_orbit`](QINilpotent/PaperII/Orbit/Conclusion.lean#L56) | Orthogonal summands and the action of the full group on them. | [reduction.tex L997](../final-paper/affinity/reduction.tex#L997) |
| `PaperII.red:ray` | Verified | [`QINilpotent.PaperII.Representation.red_ray`](QINilpotent/PaperII/Representation/Nonnegative.lean#L64) | Non-negativity is extended from the chamber stabiliser to the stipulated subgroup. | [reduction.tex L1076](../final-paper/affinity/reduction.tex#L1076) |
| `PaperII.red:test` | Verified | [`QINilpotent.PaperII.Coercivity.red_test`](QINilpotent/PaperII/Coercivity/Growth.lean#L82) [`QINilpotent.PaperII.Coercivity.global_of_tests`](QINilpotent/PaperII/Coercivity/Growth.lean#L90) | Either test suffices. The map-specific and global versions are distinguished. | [reduction.tex L1116](../final-paper/affinity/reduction.tex#L1116) |
| `PaperII.prin:highest` | Derived | [`QINilpotent.PaperII.Coercivity.ray_test`](QINilpotent/PaperII/Coercivity/Growth.lean#L40) [`QINilpotent.PaperII.Coercivity.red_test`](QINilpotent/PaperII/Coercivity/Growth.lean#L82) | Distinct torus weights are orthogonal. The stabiliser assumption supplies the non-negative coefficient for the ray test. | [reduction.tex L1223](../final-paper/affinity/reduction.tex#L1223) |
| `PaperII.red:euler` | Verified | [`QINilpotent.PaperII.Audit.Positive.euler`](QINilpotent/PaperII/AuditEuler/Complex.lean#L61) [`QINilpotent.PaperII.Audit.Positive.red_euler`](QINilpotent/PaperII/AuditEuler/Fixed.lean#L47) [`QINilpotent.PaperII.Audit.Positive.fixed_vector`](QINilpotent/PaperII/AuditEuler/Fixed.lean#L54) [`QINilpotent.PaperII.Audit.Positive.bracket_test`](QINilpotent/PaperII/AuditEuler/Theorem.lean#L51) | The determinant integral and all three fixed-class tests apply to a positive grading without horizontal generation. | [reduction.tex L1247](../final-paper/affinity/reduction.tex#L1247) |
| `PaperII.red:top` | Verified | [`QINilpotent.PaperII.Face.red_top`](QINilpotent/PaperII/Face/Top.lean#L45) | The stabiliser of the highest space acts on its generated algebra. | [reduction.tex L1279](../final-paper/affinity/reduction.tex#L1279) |
| `PaperII.red:face` | Verified | [`QINilpotent.PaperII.Face.red_face`](QINilpotent/PaperII/Face/Conclusion.lean#L55) | The non-commutation test concerns every independent pair on the face. | [reduction.tex L1295](../final-paper/affinity/reduction.tex#L1295) |
| `PaperII.red:retract` | Verified | [`QINilpotent.PaperII.Assignment.red_retract`](QINilpotent/PaperII/Assignment/Retraction.lean#L26) [`QINilpotent.PaperII.Assignment.Coordinate.trivial`](QINilpotent/PaperII/Assignment/Retraction.lean#L49) [`QINilpotent.PaperII.Audit.retract_permutation`](QINilpotent/PaperII/AuditAssignment/Theorem.lean#L23) | One fixed permutation on a common conull set. | [reduction.tex L1375](../final-paper/affinity/reduction.tex#L1375) |
| `PaperII.red:parity` | Verified | [`QINilpotent.PaperII.Bigrading.red_parity`](QINilpotent/PaperII/Bigrading/Plane.lean#L86) [`QINilpotent.PaperII.Bigrading.Plane.grading`](QINilpotent/PaperII/Bigrading/Plane.lean#L71) | Both coefficient assertions, including the exceptional odd pair. | [reduction.tex L1420](../final-paper/affinity/reduction.tex#L1420) |
| `PaperII.red:two` | Verified | [`QINilpotent.PaperII.Two.red_two`](QINilpotent/PaperII/Two/Conclusion.lean#L48) | Two generators in the setting of the preceding coefficient argument. | [reduction.tex L1512](../final-paper/affinity/reduction.tex#L1512) |
| `PaperII.red:compact` | Verified | [`QINilpotent.PaperII.Pairs.red_compact`](QINilpotent/PaperII/Pairs/Conclusion.lean#L26) | Excludes a zero symmetric derived part in the minimal example. | [reduction.tex L1563](../final-paper/affinity/reduction.tex#L1563) |
| `PaperII.red:relation` | Verified | [`QINilpotent.PaperII.Relation.red_relation`](QINilpotent/PaperII/Relation/Complex.lean#L60) [`QINilpotent.PaperII.Relation.internal`](QINilpotent/PaperII/Relation/Internal.lean#L63) | Complex relations and arbitrary complex contractions, with the real assignment consequence. | [reduction.tex L1679](../final-paper/affinity/reduction.tex#L1679) |
| `PaperII.mult:leaf` | Verified | [`QINilpotent.PaperII.Leaf.mult_leaf_one`](QINilpotent/PaperII/Leaf/First.lean#L54) [`QINilpotent.PaperII.Leaf.weighted_zero`](QINilpotent/PaperII/Leaf/First.lean#L48) [`QINilpotent.PaperII.Leaf.mult_leaf_two`](QINilpotent/PaperII/Rows/Conclusion.lean#L59) [`QINilpotent.PaperII.Audit.leaf_weight`](QINilpotent/PaperII/AuditLeaf/Theorem.lean#L18) [`QINilpotent.PaperII.Audit.leaf_constant`](QINilpotent/PaperII/AuditLeaf/Theorem.lean#L45) | A bounded Borel weight on planes extends by zero below the prescribed rank. The multiplier also has a constancy criterion. | [reduction.tex L1721](../final-paper/affinity/reduction.tex#L1721) |
| `PaperII.red:graph` | Verified | [`QINilpotent.PaperII.Graph.red_graph`](QINilpotent/PaperII/Graph/Conclusion.lean#L29) [`QINilpotent.PaperII.Graph.no_edges`](QINilpotent/PaperII/Graph/Conclusion.lean#L45) [`QINilpotent.PaperII.Audit.graph_permutation`](QINilpotent/PaperII/AuditAssignment/Theorem.lean#L38) | The common permutation acts on classes of equal open neighbourhoods. | [reduction.tex L1799](../final-paper/affinity/reduction.tex#L1799) |
| `PaperII.red:span` | Verified | [`QINilpotent.PaperII.Span.red_span`](QINilpotent/PaperII/Span/Conclusion.lean#L49) | The connected component generates the entire horizontal space from the highest space. | [reduction.tex L1849](../final-paper/affinity/reduction.tex#L1849) |
| `PaperII.mult:metric` | Verified | [`QINilpotent.PaperII.Adapted.mult_metric`](QINilpotent/PaperII/Adapted/Frame.lean#L106) | An adapted Euclidean metric makes the full group transpose stable. | [metric.tex L8](../final-paper/affinity/metric.tex#L8) |
| `PaperII.mult:root` | Verified | [`QINilpotent.PaperII.Diagram.mult_root`](QINilpotent/PaperII/Diagram/Conclusion.lean#L37) | Root identities with the Frobenius normalisation. | [roots.tex L18](../final-paper/affinity/roots.tex#L18) |
| `PaperII.common:edge` | Verified | [`QINilpotent.PaperII.Edge.common_edge`](QINilpotent/PaperII/Edge/Conclusion.lean#L40) | The two labels and absence of a double root. | [roots.tex L205](../final-paper/affinity/roots.tex#L205) |
| `PaperII.common:path` | Verified | [`QINilpotent.PaperII.Path.common_path`](QINilpotent/PaperII/Path/Conclusion.lean#L23) | The endpoint root, the proper commuting space and the dimension drop at every deletion. | [roots.tex L228](../final-paper/affinity/roots.tex#L228) |
| `PaperII.red:moment` | Verified | [`QINilpotent.PaperII.Moments.red_moment`](QINilpotent/PaperII/Moments/Conclusion.lean#L32) [`QINilpotent.PaperII.Audit.moments`](QINilpotent/PaperII/AuditMeasure/Equation.lean#L55) | Countable global polynomial pairs, including the zero parameter space. Completed measurable domains suffice. | [branches.tex L104](../final-paper/affinity/branches.tex#L104) |
| `PaperII.red:separate` | Verified | [`QINilpotent.PaperII.Separation.red_separate`](QINilpotent/PaperII/Separation/Conclusion.lean#L59) [`QINilpotent.PaperII.Audit.separate`](QINilpotent/PaperII/AuditMeasure/Equation.lean#L65) | Disjoint admissible branches up to null sets. The split hypothesis implies the rank condition. | [branches.tex L169](../final-paper/affinity/branches.tex#L169) |
| `PaperII.red:extension` | Verified | [`QINilpotent.PaperII.Flow.extend`](QINilpotent/PaperII/Flow/Extension.lean#L42) [`QINilpotent.PaperII.Audit.extend`](QINilpotent/PaperII/AuditMeasure/Details.lean#L35) | One branch on a set of positive measure gives the identity everywhere, surjectivity of the projection and invariance under the complete flows. | [branches.tex L214](../final-paper/affinity/branches.tex#L214) |
| `PaperII.red:planes` | Verified | [`QINilpotent.PaperII.Planes.red_planes`](QINilpotent/PaperII/Planes/Orbit.lean#L63) | The polynomial and domain may vary with the element of the dense set. | [branches.tex L275](../final-paper/affinity/branches.tex#L275) |
| `PaperII.red:rows` | Verified | [`QINilpotent.PaperII.RowLeaves.red_rows`](QINilpotent/PaperII/RowLeaves/Criterion.lean#L41) | Some non-trivial lowering parameter fails the branch criterion. | [branches.tex L321](../final-paper/affinity/branches.tex#L321) |
| `PaperII.red:reduction` | Verified | [`QINilpotent.PaperII.Reduction.red_reduction`](QINilpotent/PaperII/Reduction/Conclusion.lean#L31) | Irreducibility for the identity component and non-zero symmetric derived action. | [branches.tex L415](../final-paper/affinity/branches.tex#L415) |
| `PaperII.prin:parallel` | Derived | [`QINilpotent.PaperII.RowLeaves.Coset.le`](QINilpotent/PaperII/RowLeaves/Coset.lean#L53) | Apply the inclusion to the two cosets in both orders. | [branches.tex L24](../final-paper/affinity/branches.tex#L24) |
| `PaperII.prin:gauss` | Applications | [`QINilpotent.PaperII.RowLeaves.red_rows`](QINilpotent/PaperII/RowLeaves/Criterion.lean#L41) [`QINilpotent.PaperII.GraphLimit.no_rank`](QINilpotent/PaperII/GraphLimit/Rank.lean#L55) [`QINilpotent.PaperII.LinearLaw.impossible`](QINilpotent/PaperII/LinearLaw/Rigidity.lean#L44) | The highest-space application uses irreducibility of the normalised blocks. For the irreducible orbit argument Lean excludes rank one in the linear constraints. These cover uses within the two reductions. | [branches.tex L47](../final-paper/affinity/branches.tex#L47) |
| `PaperII.flux:div` | Verified | [`QINilpotent.PaperII.Area.flux_div`](QINilpotent/PaperII/Area/Conclusion.lean#L72) [`QINilpotent.PaperII.Audit.divergence`](QINilpotent/PaperII/AuditMeasure/Law.lean#L53) | A locally constant representative suffices off the image of the boundary. | [flux.tex L22](../final-paper/affinity/flux.tex#L22) |
| `PaperII.flux:separate` | Verified | [`QINilpotent.PaperII.Projection.flux_separate`](QINilpotent/PaperII/Projection/Conclusion.lean#L54) [`QINilpotent.PaperII.Audit.flux`](QINilpotent/PaperII/AuditMeasure/Theorem.lean#L29) | The commuting-pair and norm tests replace the direct sum hypothesis. | [flux.tex L186](../final-paper/affinity/flux.tex#L186) |
| `PaperII.mult:plane` | Verified | [`QINilpotent.PaperII.Plane.mult_plane`](QINilpotent/PaperII/Plane/Conclusion.lean#L61) | The positively oriented part of the pulled-back constant one-form is weakly closed. | [highest.tex L30](../final-paper/affinity/highest.tex#L30) |
| `PaperII.mult:complex` | Verified | [`QINilpotent.PaperII.EntirePlane.mult_complex`](QINilpotent/PaperII/Entire/Conclusion.lean#L73) [`QINilpotent.PaperII.Audit.complex`](QINilpotent/PaperII/AuditMeasure/Theorem.lean#L46) | The commuting partner and complex structure may be chosen separately for each spanning vector. | [highest.tex L85](../final-paper/affinity/highest.tex#L85) |
| `PaperII.mult:multiple` | Verified | [`QINilpotent.PaperII.Quarter.mult_multiple`](QINilpotent/PaperII/Quarter/Conclusion.lean#L64) | The highest space is one-dimensional in the first reduction. | [highest.tex L157](../final-paper/affinity/highest.tex#L157) |
| `PaperII.mult:membership` | Verified | [`QINilpotent.PaperII.OrbitForms.mult_membership`](QINilpotent/PaperII/OrbitForms/Membership.lean#L34) | The commuting test space may be smaller than the space whose orbit is tested. | [multiple.tex L21](../final-paper/affinity/multiple.tex#L21) |
| `PaperII.mult:projection` | Verified | [`QINilpotent.PaperII.LinearLaw.mult_projection`](QINilpotent/PaperII/LinearLaw/Conclusion.lean#L38) [`QINilpotent.PaperII.Audit.projection`](QINilpotent/PaperII/AuditLeaf/Representative.lean#L22) | The kernel test applies if two distinct graphs occur in one orbit. | [multiple.tex L66](../final-paper/affinity/multiple.tex#L66) |
| `PaperII.mult:wall` | Verified | [`QINilpotent.PaperII.Wall.mult_wall`](QINilpotent/PaperII/Wall/Conclusion.lean#L47) [`QINilpotent.PaperII.Wall.one`](QINilpotent/PaperII/Wall/Conclusion.lean#L77) | Full support on a proper commuting face under the stipulated dimension drops. | [multiple.tex L192](../final-paper/affinity/multiple.tex#L192) |
| `PaperII.mult:proper` | Verified | [`QINilpotent.PaperII.WallLine.mult_proper`](QINilpotent/PaperII/WallLine/Conclusion.lean#L51) | Includes movement of the active node when another active node is present. | [multiple.tex L321](../final-paper/affinity/multiple.tex#L321) |
| `PaperII.mult:path` | Verified | [`QINilpotent.PaperII.Propagation.mult_path`](QINilpotent/PaperII/Propagation/Conclusion.lean#L46) | Propagation along the connected component of a proper active reduced wall. | [multiple.tex L417](../final-paper/affinity/multiple.tex#L417) |
| `PaperII.mult:rotation` | Verified | [`QINilpotent.PaperII.DoubleWall.Pair.multiplicities`](QINilpotent/PaperII/DoubleWall/Multiplicities.lean#L29) [`QINilpotent.PaperII.DoubleWall.Pair.row_one`](QINilpotent/PaperII/Rotations/Table.lean#L41) [`QINilpotent.PaperII.DoubleWall.Pair.row_three`](QINilpotent/PaperII/Rotations/Table.lean#L52) [`QINilpotent.PaperII.DoubleWall.Pair.row_seven`](QINilpotent/PaperII/Rotations/Table.lean#L68) [`QINilpotent.PaperII.DoubleWall.Pair.complex_linear`](QINilpotent/PaperII/NeutralGroup/Conclusion.lean#L45) [`QINilpotent.PaperII.DoubleWall.mult_rotation`](QINilpotent/PaperII/NeutralGroup/Conclusion.lean#L54) | Separate checks for the three possible multiplicities, the eigenspaces and the neutral action. | [multiple.tex L499](../final-paper/affinity/multiple.tex#L499) |
| `PaperII.mult:neutral` | Verified | [`QINilpotent.PaperII.WallSpectrum.Setting.logarithm`](QINilpotent/PaperII/WallSpectrum/Resolution.lean#L54) [`QINilpotent.PaperII.WallSpectrum.Setting.formula`](QINilpotent/PaperII/WallSpectrum/Formula.lean#L24) [`QINilpotent.PaperII.Neutral.Resolution.equivariant`](QINilpotent/PaperII/Neutral/Determinant.lean#L27) [`QINilpotent.PaperII.WallSpectrum.mult_neutral`](QINilpotent/PaperII/WallSpectrum/Test.lean#L56) | The maximum eigenspace is computed on homology, including the determinant action. | [multiple.tex L569](../final-paper/affinity/multiple.tex#L569) |
| `PaperII.mult:simple` | Verified | [`QINilpotent.PaperII.DerivedSplit.mult_simple`](QINilpotent/PaperII/DerivedSplit/Conclusion.lean#L44) [`QINilpotent.PaperII.DerivedSplit.from_reduction`](QINilpotent/PaperII/DerivedSplit/Conclusion.lean#L50) | The split alternative and the remaining single reduced root. | [multiple.tex L603](../final-paper/affinity/multiple.tex#L603) |
| `PaperII.split:root` | Verified | [`QINilpotent.PaperII.Serre.split_root`](QINilpotent/PaperII/SerreQuotient/Conclusion.lean#L43) | Assume integral highest labels as explained above. | [split.tex L48](../final-paper/affinity/split.tex#L48) |
| `PaperII.split:layers` | Verified | [`QINilpotent.PaperII.OrthogonalModel.split_layers_vector`](QINilpotent/PaperII/OrthogonalLayers/Conclusion.lean#L27) [`QINilpotent.PaperII.OrthogonalModel.split_layers_symmetric`](QINilpotent/PaperII/OrthogonalLayers/Conclusion.lean#L35) [`QINilpotent.PaperII.Audit.Orthogonal.both`](QINilpotent/PaperII/AuditOrthogonal/Theorem.lean#L16) | Both orthogonal models are constructed in every indicated dimension, including three and four. | [split.tex L105](../final-paper/affinity/split.tex#L105) |
| `PaperII.split:euler` | Verified | [`QINilpotent.PaperII.RankOne.Data.split_euler`](QINilpotent/PaperII/RankFixed/Euler.lean#L49) [`QINilpotent.PaperII.RankOne.Data.split_euler_fixed`](QINilpotent/PaperII/RankFixed/Euler.lean#L69) | The coefficient and the fixed-vector criteria are separate implications. | [split.tex L265](../final-paper/affinity/split.tex#L265) |
| `PaperII.split:chain` | Verified | [`QINilpotent.PaperII.RankOne.Data.split_chain`](QINilpotent/PaperII/ThreeChain/Conclusion.lean#L41) | Includes the exceptional step-three case. | [split.tex L323](../final-paper/affinity/split.tex#L323) |
| `PaperII.split:q2` | Verified | [`QINilpotent.PaperII.RankOne.Data.split_q2`](QINilpotent/PaperII/LightChanges/Conclusion.lean#L49) | The quadratic case needs no additional vanishing assumption. | [split.tex L352](../final-paper/affinity/split.tex#L352) |
| `PaperII.split:quartic` | Verified | [`QINilpotent.PaperII.RankOne.Data.split_quartic`](QINilpotent/PaperII/LightChanges/Conclusion.lean#L54) | The vanishing of the first lowered brackets is explicit. | [split.tex L414](../final-paper/affinity/split.tex#L414) |
| `PaperII.split:enlarged` | Verified | [`QINilpotent.PaperII.RankOne.Data.split_enlarged`](QINilpotent/PaperII/LargeLine/Conclusion.lean#L42) | The higher even case uses the stated lower bound on the auxiliary parameter. | [split.tex L486](../final-paper/affinity/split.tex#L486) |
| `PaperII.split:one` | Verified | [`QINilpotent.PaperII.RankOne.Data.split_one`](QINilpotent/PaperII/Binary/Conclusion.lean#L43) | A single reduced positive root and a highest line. | [split.tex L609](../final-paper/affinity/split.tex#L609) |
| `PaperII.split:sign` | Verified | [`QINilpotent.PaperII.Higher.Frame.split_sign_deriv`](QINilpotent/PaperII/Higher/Infinitesimal.lean#L49) [`QINilpotent.PaperII.Higher.Frame.split_sign`](QINilpotent/PaperII/Higher/Sign.lean#L54) | Positive exterior degree is required. The highest equations hold modulo boundaries. | [split.tex L715](../final-paper/affinity/split.tex#L715) |
| `PaperII.split:five` | Verified | [`QINilpotent.PaperII.Higher.Frame.split_five`](QINilpotent/PaperII/FiveFaces/Five.lean#L55) | Diagram, marks and the first two layers for each row. | [split.tex L776](../final-paper/affinity/split.tex#L776) |
| `PaperII.split:volumes` | Verified | [`QINilpotent.PaperII.Higher.Frame.split_volumes`](QINilpotent/PaperII/TripleSelection/Volumes.lean#L37) | Excludes the five rows on the first route. | [split.tex L916](../final-paper/affinity/split.tex#L916) |
| `PaperII.split:final` | Verified | [`QINilpotent.PaperII.FirstProof.no_reduced`](QINilpotent/PaperII/FirstProof/End.lean#L30) [`QINilpotent.PaperII.FirstProof.split_final`](QINilpotent/PaperII/FirstProof/Irreducible.lean#L38) | The first proof concludes from the highest line under its standing hypotheses. | [split.tex L996](../final-paper/affinity/split.tex#L996) |
| `PaperII.short:translations` | Verified | [`QINilpotent.PaperII.Short.Context.translations`](QINilpotent/PaperII/ShortTranslation/Theorem.lean#L32) | Conjugation supplies the bounded displacement in layers one and two, with the irreducibility test on the blocks. | [leaves.tex L17](../final-paper/affinity/leaves.tex#L17) |
| `PaperII.short:endleaf` | Verified | [`QINilpotent.PaperII.Short.endleaf`](QINilpotent/PaperII/ShortSigned/Endleaf.lean#L60) [`QINilpotent.PaperII.Short.Projected.endleaf`](QINilpotent/PaperII/ShortLeaves/End.lean#L78) [`QINilpotent.PaperII.Audit.signed_coset`](QINilpotent/PaperII/AuditMeasure/Details.lean#L43) | Non-zero signed image gives equality with a left coset. | [leaves.tex L179](../final-paper/affinity/leaves.tex#L179) |
| `PaperII.short:line` | Verified | [`QINilpotent.PaperII.Short.Context.line`](QINilpotent/PaperII/ShortTop/Line.lean#L56) [`QINilpotent.PaperII.Short.absolute`](QINilpotent/PaperII/ShortTop/Absolute.lean#L23) | Both the real line and absolute irreducibility. | [commuting-pair.tex L11](../final-paper/affinity/commuting-pair.tex#L11) |
| `PaperII.short:face` | Verified | [`QINilpotent.PaperII.Short.Context.face`](QINilpotent/PaperII/ShortWall/Theorem.lean#L29) | A proper face containing an active node commutes. The additional conclusions use the deletion condition. | [walls.tex L11](../final-paper/affinity/walls.tex#L11) |
| `PaperII.short:marks` | Verified | [`QINilpotent.PaperII.Short.Context.marks`](QINilpotent/PaperII/ShortMarks/Theorem.lean#L69) | Mark and multiplicity one, no double root, and a commuting wall. | [walls.tex L255](../final-paper/affinity/walls.tex#L255) |
| `PaperII.short:splitform` | Verified | [`QINilpotent.PaperII.Short.Context.split`](QINilpotent/PaperII/ShortSplit/Theorem.lean#L36) | The derived symmetric torus is split in restricted rank at least two. | [multiplicity.tex L13](../final-paper/affinity/multiplicity.tex#L13) |
| `PaperII.sym:loss` | Verified | [`QINilpotent.PaperII.SymbolComplex.Cohom.Manuscript.sym_loss`](QINilpotent/PaperII/SymbolCohomologyAudit/Theorem.lean#L37) [`QINilpotent.PaperII.SymbolComplex.Cohom.Manuscript.loss_coordinates`](QINilpotent/PaperII/SymbolCohomologyAudit/Coordinates.lean#L44) [`QINilpotent.PaperII.SymbolComplex.Cohom.Manuscript.coefficientwise`](QINilpotent/PaperII/SymbolCohomologyAudit/Coordinates.lean#L50) [`QINilpotent.PaperII.SymbolComplex.Cohom.Manuscript.derived_complex`](QINilpotent/PaperII/SymbolCohomologyAudit/Scope.lean#L33) [`QINilpotent.PaperII.SymbolComplex.Cohom.Manuscript.exterior_zero`](QINilpotent/PaperII/SymbolCohomologyAudit/Scope.lean#L77) | The two alternatives apply separately on each highest-vector space for inverse pullback. Both targets include all Carnot weights. The simple-root coefficients are unique for every chamber. Exterior degree is `n+1`. In degree zero the derived action is trivial. | [symboltest.tex L43](../final-paper/affinity/symboltest.tex#L43) |
| `PaperII.short:relation` | Verified | [`QINilpotent.PaperII.SymbolComplex.Cohom.Manuscript.short_relation`](QINilpotent/PaperII/SymbolCohomologyAudit/Minimal.lean#L68) [`QINilpotent.PaperII.SymbolComplex.Cohom.Manuscript.consequence`](QINilpotent/PaperII/SymbolCohomologyAudit/Minimal.lean#L75) [`QINilpotent.PaperII.SymbolComplex.Cohom.Inverse.relations_action`](QINilpotent/PaperII/SymbolCohomologyInverse/Presentation.lean#L68) [`QINilpotent.PaperII.SymbolComplex.Cohom.Inverse.mark_iff`](QINilpotent/PaperII/SymbolCohomologyInverse/Coroot.lean#L45) | Negative transpose transports the positive system and the marked roots to cohomology. A nonsimple loss leads to a strictly smaller marked simple loss in a strictly higher degree. | [loss.tex L18](../final-paper/affinity/loss.tex#L18) |
| `PaperII.short:euler` | Verified | [`QINilpotent.PaperII.Short.short_euler`](QINilpotent/PaperII/ShortFixed/Theorem.lean#L49) | An even layer and a positive fixed eigenvector suffice in both restricted root systems. | [rankone.tex L24](../final-paper/affinity/rankone.tex#L24) |
