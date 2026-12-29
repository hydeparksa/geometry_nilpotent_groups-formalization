# Formalisation status

The inventory tracks 59 statement labels in Paper I and 77 in Paper II.
For the statements on simply connected Lie groups, start with
[Main.classification](QINilpotent/PaperI/SimplyConnected/Classification.lean),
[Main.first](QINilpotent/PaperII/SimplyConnected/First.lean) and
[Main.second](QINilpotent/PaperII/SimplyConnected/Second.lean).
All three are proved without an external theorem hypothesis. The [direct estimate](HEAT-ESTIMATE.md) supplies the two analytic inputs to the classification.

The 59 statements of Paper I and the original 73 of Paper II have Lean counterparts.
The four statements extracted in Paper II on 29 December have audit entries
for their component results or applications.
The [Paper I audit](AUDIT-PAPER-I.md) and [Paper II audit](AUDIT-PAPER-II.md)
link each label to its Lean theorems. The table below summarises Paper II. The detailed
accounts of [Paper II](#common-algebra-and-paper-ii) and [Paper I](#paper-i)
explain the models and intermediate reductions. Both proofs of affinity are
checked on simply connected Lie groups. The [scope of the formalisation](README.md)
and [manuscript notes](REPAIRS.md) describe differences in formulation and proof.
The [TeX revision guide](TEX-EDITS.md) links the changes to the lines of the drafts.

| Paper II result | Lean entry points | Scope |
| --- | --- | --- |
| red:module | [Weak.finite_type](QINilpotent/PaperII/Polynomial/Criterion.lean) | Homogeneous left identities and polynomial solutions on connected open sets, including polynomial right hand sides. |
| red:gradient | [Sobolev.projected_gradient](QINilpotent/PaperII/Sobolev/ProjectedGradient.lean) | Polynomiality and the Hilbert–Schmidt estimate for smooth or weak square-integrable gradients. |
| red:normal | [Stratified.scalar and Stratified.normal](QINilpotent/PaperII/Carnot/Normal.lean) | Both kinds of coset are mapped onto cosets. |
| red:shift | [Stratified.comparison](QINilpotent/PaperII/Carnot/Comparison.lean) | Includes both translation identities and the bracket formula. |
| red:minimal | [Stratified.minimal_of_failure and MinimalCase.full_irreducible](QINilpotent/PaperII/Minimal/Rank.lean) | Any failure gives a normalised example of least horizontal rank at the same upper step bound. |
| red:closed | [Forms.red_closed](QINilpotent/PaperII/Forms/Target.lean) | One density works simultaneously for every permitted cycle and closed form. |
| red:cofactor | [Stratified.red_cofactor](QINilpotent/PaperII/Cofactor/Conclusion.lean) | Signed adjugate, horizontal chain rule, local bounds, source divergence and the null-preimage assertion. |
| red:orientation | [Degree.red_orientation](QINilpotent/PaperII/Degree/Orientation.lean) | The signed integral computes degree. Each Pansu differential of a bilipschitz map has this sign. Conjugates of left translations have degree one. |
| red:energy | [Decay.red_energy](QINilpotent/PaperII/Decay/Criterion.lean) | Global affinity from a coercive test for each sufficiently large bound. |
| red:normalenergy | [Decay.red_normalenergy](QINilpotent/PaperII/Decay/Criterion.lean) | Affinity for a specified map with blocks in a right coset. The subgroup must contain the identity component. |
| mult:metric | [Adapted.mult_metric](QINilpotent/PaperII/Adapted/Frame.lean) | In a Euclidean frame the full group is transpose stable and contains the positive powers in its identity component. See also [PolarGroup.transpose and PolarGroup.powers](QINilpotent/PaperII/Adapted/Powers.lean). |
| red:roots | [Roots.red_roots](QINilpotent/PaperII/Roots/Conclusion.lean) | Trace and restricted root decompositions, compact chamber representatives and both identities in red:norm. Applies to any regular direction in the adapted frame. |
| red:orbit | [Orbit.red_orbit](QINilpotent/PaperII/Orbit/Conclusion.lean) | The top summands, compression and extension, both chart equalities and the non-vanishing assertion. |
| red:ray | [Representation.red_ray](QINilpotent/PaperII/Representation/Nonnegative.lean) | For every finite-dimensional representation with the stated transpose property and a smooth extension to operators. [Homology.representation](QINilpotent/PaperII/Homology/Quotient.lean) constructs such an action on each homogeneous homology space. |
| red:test | [Coercivity.red_test and global_of_tests](QINilpotent/PaperII/Coercivity/Growth.lean) | Both criteria for a specified map and for the full group. A non-zero triple bracket expresses the step condition. The unboundedness criterion allows any direction in the derived algebra. |
| red:euler | [Graded.euler](QINilpotent/PaperII/Euler/Lie.lean), [red_euler and fixed_vector_test](QINilpotent/PaperII/Euler/Test.lean), [bracket_test](QINilpotent/PaperII/Euler/Bracket.lean) | In the stratified model, for any compact group acting continuously by graded automorphisms. The [Euler identity](QINilpotent/PaperII/Euler/Cancellation.lean) applies to any equivariant exterior complex with zero first boundary. [Audit.Positive](QINilpotent/PaperII/AuditEuler/Theorem.lean) gives the identity and all three fixed-class tests for an arbitrary positive finite-dimensional grading. |
| red:top | [Face.red_top](QINilpotent/PaperII/Face/Top.lean) | Affinity for the specified map under the compact stabiliser hypothesis on a positive-degree class of the highest leaf, with no invariant representative required. |
| red:face | [Face.red_face](QINilpotent/PaperII/Face/Conclusion.lean) | Global affinity for an ordinary convex face of the horizontal weight polytope. The passage to an exposing direction is proved in Lean. |
| red:retract | [Assignment.red_retract and Coordinate.trivial](QINilpotent/PaperII/Assignment/Retraction.lean) | The inverse assignment of a given target with a graded coordinate retraction is constant almost everywhere. In the normalised irreducible case any such target of dimension at least two is the whole horizontal space. |
| red:parity | [Bigrading.red_parity and Plane.grading](QINilpotent/PaperII/Bigrading/Plane.lean) | The two non-vanishing coefficients, including the exceptional odd case, for the dimensions of the actual bidegree spaces. |
| red:two | [Two.red_two](QINilpotent/PaperII/Two/Conclusion.lean) | Global affinity for the two-generator monomial case with independent scalings, a swap and zero first kernel. |
| red:compact | [Pairs.red_compact](QINilpotent/PaperII/Pairs/Conclusion.lean) | In the polar frame the derived Lie algebra contains a non-zero symmetric direction, assuming normalisation, irreducibility of the realised blocks, zero first kernel and a non-zero triple. |
| red:relation | [Relation.red_relation](QINilpotent/PaperII/Relation/Complex.lean), [Relation.internal](QINilpotent/PaperII/Relation/Internal.lean) | The weak derivative for a complex relation and an arbitrary complex covector, and constancy of the assignment in the real case. |
| mult:leaf | [Leaf.mult_leaf_one and weighted_zero](QINilpotent/PaperII/Leaf/First.lean), [Leaf.mult_leaf_two](QINilpotent/PaperII/Rows/Conclusion.lean) | Weighted weak closedness for a Lipschitz map of rank at most d and constancy of the multiplier for a bilipschitz embedding. Planes carry the Borel structure given by frames. |
| red:graph | [Graph.red_graph and no_edges](QINilpotent/PaperII/Graph/Conclusion.lean) | For every source class the assignment of its sum is constant almost everywhere. In the normalised irreducible case no graph satisfying these hypotheses has an edge. |
| red:span | [Span.red_span](QINilpotent/PaperII/Span/Conclusion.lean) | In the polar frame with normalisation, irreducible realised blocks, zero first kernel and a non-zero triple, the highest space for a regular direction separating horizontal weights generates under the identity component. |
| mult:root | [Diagram.mult_root](QINilpotent/PaperII/Diagram/Conclusion.lean) | The normalised commutator and string identities, integrality at the top, divided-power isometry, orthogonal reflection, skew rotations and generation by the negative simple spaces. |
| common:edge | [Edge.common_edge](QINilpotent/PaperII/Edge/Conclusion.lean) | The first edge from multiplicity one to multiplicity at least two has Cartan numbers two and one. The short node has no double. |
| common:path | [Path.common_path](QINilpotent/PaperII/Path/Conclusion.lean) | For an induced path with the specified multiplicities and marks, the sum is a reduced positive root of label two. The face is proper and commuting, contains a vector of twice that loss and loses at least two dimensions on omission of a node. |
| red:moment | [Moments.red_moment](QINilpotent/PaperII/Moments/Conclusion.lean) | Countably many polynomial pairs from the horizontal equation, including the zero parameter space. [Equation](QINilpotent/PaperII/Moments/Equation.lean) includes almost everywhere nonsingularity of the Pansu differential. |
| red:separate | [Separation.red_separate](QINilpotent/PaperII/Separation/Conclusion.lean) | The complex rank test and disjoint admissible pieces for the block criterion. Includes a separate corollary for zero parameters. |
| red:extension | [Flow.extend](QINilpotent/PaperII/Flow/Extension.lean) | Global polynomial identity, surjectivity of the projected map, and complete polynomial flows preserving the image. Horizontal differential agreement follows from agreement on the initial set. |
| red:planes | [Planes.red_planes](QINilpotent/PaperII/Planes/Orbit.lean) | Dense good postcompositions force a fixed image plane. The proof gives equality with a coset of the generated subgroup. |
| red:rows | [RowLeaves.red_rows](QINilpotent/PaperII/RowLeaves/Criterion.lean) | In a normalised irreducible counterexample with non-compact derived action and a cyclic highest space, some nonzero lowering parameter fails the branch criterion. |
| red:reduction | [Reduction.red_reduction](QINilpotent/PaperII/Reduction/Conclusion.lean) | Every nonzero vector generates under the identity component. The derived algebra has nonzero symmetric part. |
| flux:div | [Area.flux_div](QINilpotent/PaperII/Area/Conclusion.lean) | Local constancy of the literal signed fibre counts implies admissibility. The signed area formula, almost-everywhere finiteness of the fibres and the equivalent density criterion are proved internally. |
| flux:separate | [Projection.flux_separate](QINilpotent/PaperII/Projection/Conclusion.lean) | In horizontal dimension at least three, a spanning family of commuting orthonormal pairs and the similarity identity give the complex rank condition and admissibility of every polynomial branch. |
| mult:plane | [Plane.mult_plane](QINilpotent/PaperII/Plane/Conclusion.lean) | For an injective locally Lipschitz map from the complex plane with rank two and complex image line almost everywhere, the positive part of every real constant one-form pullback is weakly closed. |
| mult:complex | [EntirePlane.mult_complex](QINilpotent/PaperII/Entire/Conclusion.lean) | The complex structure and the commuting plane may depend on the spanning direction. The sign may initially vary on every translate. |
| mult:multiple | [Quarter.mult_multiple](QINilpotent/PaperII/Quarter/Conclusion.lean) | In the reduced case the highest space of a generating chamber has real dimension one. |
| mult:membership | [OrbitForms.mult_membership](QINilpotent/PaperII/OrbitForms/Membership.lean) | The larger plane has one orbit label at every horizontal block in the full group. Only the smaller plane need commute. |
| mult:projection | [LinearLaw.mult_projection](QINilpotent/PaperII/LinearLaw/Conclusion.lean) | In the reduced case, the projection and graph kernel hypotheses on the distinguished orbit alone rule out the normalised counterexample. |
| mult:wall | [Wall.mult_wall and Wall.one](QINilpotent/PaperII/Wall/Conclusion.lean) | Every full-support loss on a separated commuting face is reached by root evaluation. Both obstructions follow, including mark one at every commuting active wall. |
| mult:proper | [WallLine.mult_proper](QINilpotent/PaperII/WallLine/Conclusion.lean) | In a reduced counterexample each proper active reduced wall commutes and has mark and root multiplicity one. If another node is active, some element of the chamber group moves this root. |
| mult:path | [Propagation.mult_path](QINilpotent/PaperII/Propagation/Conclusion.lean) | Every node connected to such a wall has root multiplicity one. Connectivity is the reflexive transitive closure of negative pairing between simple roots. |
| mult:rotation | [Pair.multiplicities](QINilpotent/PaperII/DoubleWall/Multiplicities.lean), [the table](QINilpotent/PaperII/Rotations/Table.lean), [Pair.complex_linear and mult_rotation](QINilpotent/PaperII/NeutralGroup/Conclusion.lean) | All three dimensions, images and eigenvalues in real parameter spaces. The connected neutral action, unitary and antiunitary alternatives and determinant character are proved for the chamber stabiliser of the root. |
| mult:neutral | [Setting.logarithm](QINilpotent/PaperII/WallSpectrum/Resolution.lean), [Setting.formula](QINilpotent/PaperII/WallSpectrum/Formula.lean), [equivariance](QINilpotent/PaperII/Neutral/Determinant.lean) and [mult_neutral](QINilpotent/PaperII/WallSpectrum/Test.lean) | Maximal homology on an active wall, with the positive determinant line trivialised by a basis. A non-zero homogeneous class of positive loss fixed by the chamber stabiliser gives affinity under the standing hypotheses. |
| mult:simple | [DerivedSplit.mult_simple and from_reduction](QINilpotent/PaperII/DerivedSplit/Conclusion.lean) | In a reduced counterexample either there is a single reduced positive root of multiplicity greater than one or the derived algebra is real semisimple with a split Cartan. The highest line is unchanged on restriction. |
| split:root | [Serre.split_root](QINilpotent/PaperII/SerreQuotient/Conclusion.lean) | The positive Serre algebra, the orbit and multiplicity criterion, the bound in every degree, finite layers, the action by derivations and the equivariant surjection onto the given algebra. |
| split:layers | [split_layers_vector and split_layers_symmetric](QINilpotent/PaperII/OrthogonalLayers/Conclusion.lean) | Both positive-degree identifications in signed diagonal coordinates with the ordinary simple system, first weight coordinate and highest vector of the statement. Includes the new length, the prescribed generator images and the matrix brackets in every sum of positive degrees. |
| split:euler | [Data.split_euler and Data.split_euler_fixed](QINilpotent/PaperII/RankFixed/Euler.lean) | Invariant Euler coefficient in signed exterior dimensions at a specified ordinary degree and loss, including the fixed line consequence. The full chamber group can be used in any degree. In even degree the [normalised group](QINilpotent/PaperII/RankFixed/Signs.lean) gives exactly the same fixed spaces. |
| split:chain | [Data.split_chain](QINilpotent/PaperII/ThreeChain/Conclusion.lean) | The last non-zero column, with the strict product inequality or the step-three exception. The proof tests the three-chain itself and uses split:euler if its boundary term is non-zero. |
| split:q2 | [Data.split_q2](QINilpotent/PaperII/LightChanges/Conclusion.lean) | The quadratic string. A new difference of four-chains gives a uniform proof including step three and one transverse dimension. |
| split:quartic | [Data.split_quartic](QINilpotent/PaperII/LightChanges/Conclusion.lean) | The quartic string with commuting first lowered level. Both rows of the four-chain test are checked. |
| split:enlarged | [Data.split_enlarged](QINilpotent/PaperII/LargeLine/Conclusion.lean) | Affinity for a reduced single root with highest line, coroot value above four and at least two parameters. Includes the non-commuting first column. |
| split:one | [Data.split_one](QINilpotent/PaperII/Binary/Conclusion.lean) | Every one-root case with reduced positive root and highest line, including multiplicity one. |
| split:sign | [Frame.split_sign_deriv](QINilpotent/PaperII/Higher/Infinitesimal.lean) and [Frame.split_sign](QINilpotent/PaperII/Higher/Sign.lean) | Internal highest classes of positive exterior degree. The weight, homogeneity and highest equations are modulo boundaries. |
| split:five | [Frame.split_five](QINilpotent/PaperII/FiveFaces/Five.lean) | The five ordered diagrams with both highest weights, absolute irreducibility, dimensions and a presentation fixing the bracket up to a unique identification of its second layer. |
| split:volumes | [Higher.Frame.split_volumes](QINilpotent/PaperII/TripleSelection/Volumes.lean) | The positive volume, with the neutral horizontal factor precisely when needed, excludes all five rows. |
| split:final | [FirstProof.no_reduced](QINilpotent/PaperII/FirstProof/End.lean) and [FirstProof.split_final](QINilpotent/PaperII/FirstProof/Irreducible.lean) | The argument excludes every reduced counterexample. The global statement follows for any irreducible identity component and non-zero third layer. |
| aff:main | [FirstProof.aff_main](QINilpotent/PaperII/FirstProof/Global.lean) and [SecondProof.aff_main](QINilpotent/PaperII/SecondProof/Global.lean) | The centraliser condition on the second stratum implies global affinity. Both routes give the equivalent first-kernel formulation. |
| intro:translation | [Statements.intro_translation](QINilpotent/PaperII/Statements/Translation.lean) | The displacement conclusion for every chosen Pansu block and either branch of the leaf hypothesis. |
| intro:energy | [Statements.intro_energy](QINilpotent/PaperII/Statements/Energy.lean) | The unprojected coercive inequality in the operator norm implies affinity by the analytic argument of red:energy. |
| short:translations | [Short.Context.translations](QINilpotent/PaperII/ShortTranslation/Theorem.lean) | Minimality supplies a non-affine conjugate of a translation of degree one with bounded first and second increments and irreducible blocks. |
| short:endleaf | [Short.endleaf](QINilpotent/PaperII/ShortSigned/Endleaf.lean) and [Projected.endleaf](QINilpotent/PaperII/ShortLeaves/End.lean) | A non-zero signed image and vanishing graph parameters give the entire coset. |
| short:line | [Short.Context.line](QINilpotent/PaperII/ShortTop/Line.lean) and [Short.absolute](QINilpotent/PaperII/ShortTop/Absolute.lean) | The highest line and absolute irreducibility for the derived algebra. Complex subspaces are pairs of real coordinates stable under multiplication by the imaginary unit. |
| short:euler | [Short.short_euler](QINilpotent/PaperII/ShortFixed/Theorem.lean) | A fixed vector of positive value in an even layer gives affinity, including when a double root occurs. |
| short:face | [Short.Context.face](QINilpotent/PaperII/ShortWall/Theorem.lean) | Proper faces containing an active node commute. Under the deletion bound there is an inactive outside node and every full-support weight space is reached by the corresponding root operators. |
| short:marks | [Short.Context.marks](QINilpotent/PaperII/ShortMarks/Theorem.lean) | In rank at least two each active simple node has mark and multiplicity one, has no double and gives a commuting wall. |
| short:splitform | [Short.Context.split](QINilpotent/PaperII/ShortSplit/Theorem.lean) | A shortest path to a first multiple root would give a non-zero space of double loss with no corresponding root. The derived torus is split in rank at least two. |
| sym:loss | [SymbolComplex.sym_loss_roots](QINilpotent/PaperII/SymbolComplexOrder/Theorem.lean) | On a complex highest row, injective restriction with no greater degree of smaller or equal loss, or injective multiplication by the horizontal class, forces global affinity. The comparison uses the full positive root order. |
| short:relation | [Aligned.short_relation, Aligned.consequence and first_relations](QINilpotent/PaperII/SymbolComplexRelation/Theorem.lean) | Take a non-trivial highest weight in complex second cohomology. If no weight in higher degree has at most its loss, the loss is a marked simple root of the absolute root system. A non-simple loss occurs in strictly lower degree than a strictly smaller simple loss. |
| intro:relations | [Presentation.intro_relations and first_relations](QINilpotent/PaperII/SymbolPresentationWeight/Theorem.lean) | In the complex relation space of an adapted positive system, a non-trivial highest weight whose loss dominates no loss of any weight in strictly higher degree has marked simple loss. |

## Common algebra and Paper II

* [Triple tensors](QINilpotent/Common/Triple.lean) and [equivariance](QINilpotent/Common/Equivariance.lean) define S, C, K(E) and D_E as submodules. Skewness and the cyclic identity imply that C kills every slot. All four spaces transform under invertible tensor symmetries.
* [Lie realisation](QINilpotent/Common/LieTriple.lean) constructs the tensor along a linear inclusion by Jacobi. It identifies S with the horizontal centraliser of the second layer and proves that a nonzero horizontal element has nonzero brackets with both layers when S vanishes. [Examples](QINilpotent/PaperII/Shared/Examples.lean) verify the two coordinate tensors of §1. The free model has zero first kernel. The Engel model has zero common kernel and its first kernel is the Y-axis. The [free, Engel and product constructions](QINilpotent/PaperII/AuditExamples/Theorem.lean) include the universal property of the free algebra of step at most three and a non-affine bilipschitz Engel shear.
* [Invariant descent](QINilpotent/PaperII/Shared/Descent.lean) covers the descending subspace argument of Proposition red:minimal. It minimises dimension among invariant intermediate spaces to obtain the stable space. Translation comparison now supplies the shift hypothesis on leaves with zero internal triple.

### Exponential coordinates and the Carnot model

[Stratified](QINilpotent/PaperII/Carnot/Stratification.lean) describes
a Carnot group in global exponential coordinates. The chart is a
homeomorphism taking lines to one-parameter subgroups. The product
in the chart is smooth. We take a homogeneous left-invariant distance,
an injective horizontal inclusion, the scaling identity on the
generators and the assertion that their iterated brackets span, with
step at most the given bound. The proofs use finite-dimensional real
normed spaces. This is the internal model used in both proofs.

* [SmoothExp.chart_of_nilpotent and chart_of_lie](QINilpotent/Common/ManifoldLift/Theorem.lean) construct the exponential diffeomorphism of a simply connected finite-dimensional real Lie group from either nilpotence condition. [The logarithmic coframe](QINilpotent/Common/ManifoldFrame/Data.lean) scales by two under squaring. [A local primitive](QINilpotent/Common/LocalScale/Theorem.lean), [extension along rays](QINilpotent/Common/LocalOneParameter/Theorem.lean) and [lifting of translations](QINilpotent/Common/ManifoldLift/Translation.lean) give the [covering argument](QINilpotent/Common/LocalCover/Theorem.lean). [The tangent comparison](QINilpotent/Common/ManifoldBracket/Comparison.lean) identifies the resulting Lie bracket with the bracket on left-invariant vector fields.
* The [tangent stratification](QINilpotent/PaperII/AuditManifold/Stratification.lean) implies [nilpotence](QINilpotent/PaperII/AuditManifold/Nilpotent.lean). In [Audit.Rigid](QINilpotent/PaperII/AuditManifold/Horizontal.lean) the distance is an infimum of lengths of absolutely continuous horizontal curves and the differential of the automorphism preserves each layer. [Layers](QINilpotent/PaperII/AuditManifold/Layers.lean) transports the hypothesis on the second layer. [Criterion](QINilpotent/PaperII/AuditManifold/Criterion.lean) transports the bilipschitz bounds and the conclusion. [Main.first](QINilpotent/PaperII/SimplyConnected/First.lean) and [Main.second](QINilpotent/PaperII/SimplyConnected/Second.lean) require no auxiliary chart or chosen homogeneous metric.

* [Homomorphism](QINilpotent/Common/Homomorphism.lean) proves linearity
  of continuous group homomorphisms in the chart. [Adjoint](QINilpotent/Common/Adjoint.lean)
  and [LieChart](QINilpotent/Common/LieChart.lean) differentiate conjugation,
  prove the Lie identities and show that the induced maps preserve brackets.
* [LogVelocity](QINilpotent/Common/LogVelocity.lean) and
  [Dexp](QINilpotent/Common/Dexp.lean) compute the differential of the
  exponential by splitting the parameter of a line. [DexpThree](QINilpotent/Common/DexpThree.lean)
  and [BCHThree](QINilpotent/Common/BCHThree.lean) integrate the resulting
  equations in any projection killing length-four brackets. The
  coefficients of the product law are proved in Lean.
* [Layers](QINilpotent/PaperII/Carnot/Layers.lean) proves independence
  by dilation, [Filtration](QINilpotent/PaperII/Carnot/Filtration.lean)
  and [Triangular](QINilpotent/PaperII/Carnot/Triangular.lean) give
  the filtered conjugation estimates and the grading.
  [Horizontal](QINilpotent/PaperII/Carnot/Horizontal.lean) and
  [Truncation](QINilpotent/PaperII/Carnot/Truncation.lean) construct
  the coordinate data of the comparison proof, with the third layer
  included in the ambient Lie algebra.
* [Generation](QINilpotent/PaperII/Carnot/Generation.lean) proves
  generation by finite products. [Directions](QINilpotent/Common/Directions.lean)
  shows that the span of the one-parameter subgroups in any subgroup is
  closed under brackets. [OpenChart](QINilpotent/Common/OpenChart.lean)
  uses the inverse function theorem to get an identity neighbourhood
  when this span is the whole algebra.

### Subgroups and quotients

[Subalgebra](QINilpotent/Common/Subalgebra.lean) integrates subalgebras
in a finite central filtration by following the log of a product and
its velocity. Applying the same lemma to pairs gives
[Congruence](QINilpotent/Common/Congruence.lean) for Lie ideals.
[Subchart](QINilpotent/Common/Subchart.lean) and
[QuotientChart](QINilpotent/Common/QuotientChart.lean) construct
smooth exponential charts with the restricted and quotient brackets.
[LeafSpaces](QINilpotent/PaperII/Carnot/LeafSpaces.lean) identifies
the closed subgroups with the exponentials of the generated
subalgebra and the generated ideal. [Leaf](QINilpotent/PaperII/Carnot/Leaf.lean)
and [Quotient](QINilpotent/PaperII/Carnot/Quotient.lean) show that the
metrics, dilations, horizontal projections, step bound and triple tensors
pass to these groups. [CommonIdeal](QINilpotent/PaperII/Carnot/CommonIdeal.lean)
proves that the ideal of a subspace E of the common kernel is precisely
E + [V,E], with central second summand. All layers of weight at least
three survive the quotient. [CommonQuotient](QINilpotent/PaperII/Carnot/CommonQuotient.lean)
proves that each surviving layer maps bijectively and that the quotient
by the full common kernel has zero common kernel. Every bilipschitz
self-map descends with the same bounds. [QuotientLimit](QINilpotent/PaperII/Carnot/QuotientLimit.lean)
identifies the differential at the image of each Pansu point by
projecting the pointwise rescaling limit.

### Paper II §2, finite type

* [Module](QINilpotent/PaperII/FiniteType/Module.lean) proves finite
  dimension by induction on the step for a finitely generated graded
  module with no nonzero character quotient. The proof uses
  [maximal-ideal fibres](QINilpotent/PaperII/FiniteType/Fibres.lean),
  [graded lifting](QINilpotent/PaperII/FiniteType/Generation.lean)
  and [the trace obstruction](QINilpotent/PaperII/FiniteType/Central.lean).
  See [the shorter argument](REPAIRS.md#induction-on-the-step-in-redmodule).
* [LeftIdentities](QINilpotent/PaperII/FiniteType/LeftIdentities.lean)
  proves the algebraic assertion of red:module. Shift all unknown
  weights by a common constant to make them nonnegative. Modulo the
  nilpotence relations, every sufficiently long word is a homogeneous
  left consequence of the rows. [Evaluation](QINilpotent/PaperII/FiniteType/Evaluation.lean)
  gives a uniform bound of \(k+m\) when words of length \(k\) kill
  each right hand side. The bound \(m\) is independent of the solution
  and of the representation. [ContactBound](QINilpotent/PaperII/FiniteType/ContactBound.lean)
  specialises this to the two contact equations, including passage
  between complex characters and real dual coordinates.
* [Bracket](QINilpotent/PaperII/Weak/Bracket.lean) proves the field
  commutator identity and the filtration increase in exponential
  coordinates by differentiating conjugation.
  [Differential](QINilpotent/PaperII/Weak/Differential.lean) proves the
  word bound on the dual of the space of real compactly supported
  smooth tests. This uses finite dimension of the chart and smoothness
  of the product. These data are available in the exponential-coordinate model.
* [LocalConstant](QINilpotent/PaperII/Polynomial/LocalConstant.lean)
  and [Constant](QINilpotent/PaperII/Polynomial/Constant.lean) prove local
  and global constancy on connected open sets by exhibiting divergences.
  [Ordinary](QINilpotent/PaperII/Polynomial/Ordinary.lean) uses the
  Euler operator to deduce polynomiality for the full algebraic test dual.
  [Horizontal](QINilpotent/PaperII/Polynomial/Horizontal.lean) shows
  that an order \(m\) horizontal word bound gives the same order bound
  in ordinary coordinates. [Weighted](QINilpotent/PaperII/Polynomial/Weighted.lean)
  handles the converse with the step factor. For right hand sides of
  ordinary degree at most \(d\), [Criterion](QINilpotent/PaperII/Polynomial/Criterion.lean)
  gives ordinary degree at most \(cd+m\) for the solutions at step at
  most \(c\), where \(m\) is the homogeneous word bound.

### Paper II §2, projected gradient

[Jacobian](QINilpotent/PaperII/Volume/Jacobian.lean) proves that the
coordinate Jacobian of left translation is one by dilation. [Haar](QINilpotent/PaperII/Volume/Haar.lean)
identifies Haar measure with additive Haar measure in the chart and
proves inversion and right invariance.
[Decomposition](QINilpotent/PaperII/Kernel/Decomposition.lean) uses the
algebraic dual result to decompose any smooth compact test with
vanishing ordinary moments below degree \(m\) as a sum of transposed
horizontal words of length \(m\). [Rescale](QINilpotent/PaperII/Kernel/Rescale.lean)
and [Moments](QINilpotent/PaperII/Kernel/Moments.lean) construct a
mass-one kernel whose difference with its double has such a decomposition.

[Pairs](QINilpotent/PaperII/AlmostOrthogonal/Pairs.lean) and
[Powers](QINilpotent/PaperII/AlmostOrthogonal/Powers.lean) prove the
Cotlar–Stein inequality by pairing consecutive factors and using
dyadic powers of a self-adjoint operator. [Dyadic](QINilpotent/PaperII/AlmostOrthogonal/Dyadic.lean)
specialises it to geometric decay. [Action](QINilpotent/PaperII/Average/Action.lean)
constructs the averaging operators for any strongly continuous orthogonal
action on a real Hilbert space. [Derivative](QINilpotent/PaperII/Average/Derivative.lean)
differentiates the orbit of an average and
[Product](QINilpotent/PaperII/Average/Product.lean) proves decay with the
scale ratio. This gives [uniform bounds for finite sums](QINilpotent/PaperII/Average/Dyadic.lean).

[Estimate](QINilpotent/PaperII/Gradient/Estimate.lean) telescopes after
differentiating and passes to limits by difference quotients.
[Transfer](QINilpotent/PaperII/Gradient/Transfer.lean) constructs the
kernels in the required identity from the universal row relations.
[Coefficient](QINilpotent/PaperII/Gradient/Coefficient.lean) applies
these to the matrix coefficients of the representation, and
[Representation](QINilpotent/PaperII/Gradient/Representation.lean)
gives the resulting gradient bound.

[Generator](QINilpotent/PaperII/Sobolev/Generator.lean) identifies
weak derivatives in \(L^2\) with strong derivatives of the translation
orbit. [Projection](QINilpotent/PaperII/Sobolev/Projection.lean) checks
the character condition for the orthogonal projection by separating
real and imaginary parts. [Energy](QINilpotent/PaperII/Sobolev/Energy.lean)
identifies its norm with the pointwise Hilbert–Schmidt norm in \(L^2\).
[ProjectedGradient](QINilpotent/PaperII/Sobolev/ProjectedGradient.lean)
assembles both estimates with one constant. The chosen bases specify
the Euclidean metrics. The weak estimate needs no support restriction.

### Paper II §2, differentiation

[Density](QINilpotent/PaperII/Differentiation/Density.lean) proves that a
density point remains close to a given set after translating by an
arbitrary rescaled increment. [Slopes](QINilpotent/PaperII/Differentiation/Slopes.lean)
uses real differentiation along horizontal lines and Fubini to obtain
such points for sets with controlled slopes.
[Tangent](QINilpotent/PaperII/Differentiation/Tangent.lean) gives compactness
of the rescalings, convergence with moving arguments and local uniform
convergence once their pointwise limit is unique.
[TangentProjection](QINilpotent/PaperII/Differentiation/TangentProjection.lean)
shows that all tangents have the same projected horizontal increments,
independently of the base point of the increment.

[Vertical](QINilpotent/PaperII/Differentiation/Vertical.lean) and
[Uniqueness](QINilpotent/PaperII/Differentiation/Uniqueness.lean) prove
uniqueness of Lipschitz lifts with given first projection and base value.
[LipschitzHom](QINilpotent/PaperII/Differentiation/LipschitzHom.lean) and
[Pansu](QINilpotent/PaperII/Differentiation/Pansu.lean) give the graded
homomorphism and uniqueness of the tangent. Theorem `Stratified.ae_block`
is the required differentiation theorem for Lipschitz self-maps.
The local version `Stratified.ae_block_local` uses
[LocalBounds](QINilpotent/PaperII/Differentiation/LocalBounds.lean).
For a compact set of base points and a compact set of increments,
one Lipschitz constant suffices for all scales at most one.
The pointwise compactness argument allows a different bound for
each increment.
[Chain](QINilpotent/PaperII/Minimal/Chain.lean) proves uniqueness of
the block, composition and inversion. The proof uses no external
hypothesis from Pansu's paper.

### Paper II §2, normal closure

The two entry points in [NormalClosure.lean](QINilpotent/PaperII/Shared/NormalClosure.lean)
are `scalar_normal` and `normal_closure`. The latter proves preservation
**onto** cosets of both subgroups, both quotient distance estimates and
invariance of E at every differentiation point.

* [Exponential coordinates](QINilpotent/Common/Exponential.lean) give the Lie–Trotter limit from differentiability of the product at the origin. [Periods](QINilpotent/PaperII/Shared/Periods.lean) and [Normal](QINilpotent/PaperII/Shared/Normal.lean) use it to prove that the right periods of a globally Lipschitz function form a normal subgroup. [Cosets](QINilpotent/PaperII/Shared/Cosets.lean) applies this to distance from the closed normal subgroup.
* [Normalisers](QINilpotent/PaperII/Shared/Normalisers.lean) and [Curves](QINilpotent/PaperII/Shared/Curves.lean) integrate tangency even when the subgroup is not normal. [Parallel lines](QINilpotent/PaperII/Shared/ParallelLines.lean) passes from almost every base point to all translates by Fubini and continuity.
* [Haar](QINilpotent/PaperII/Shared/Haar.lean) proves that Lipschitz maps preserve Haar-null sets. [Blowup](QINilpotent/PaperII/Shared/Blowup.lean) proves invertibility of a pointwise limit of the bilipschitz rescalings. [FirstOrder](QINilpotent/PaperII/Shared/FirstOrder.lean) handles the inverse and the two directions of each generator line.

[Generated](QINilpotent/Common/Generated.lean) proves that the
exponential of every element of the span of the one-parameter subgroups
of a subgroup belongs to it. [Normal](QINilpotent/PaperII/Carnot/Normal.lean)
identifies both subgroups with the algebraic closures under products
and the indicated conjugations. It proves path connectedness of the
normal closure and supplies the almost-everywhere blocks.

### Paper II §2, translation comparison

The main entry point is [`Truncation.compare`](QINilpotent/PaperII/Shared/Reduction.lean).
For a map fixing the identity, the chosen graded differential may be
based at any point. Under the explicit hypotheses below, Lean proves

* both left and right identities of red:shifts in the third quotient,
* the bracket comparison with the chosen differential, and
* \(pF(x)-A p(x)\in K(E)\) at every point.

The identities hold for all exponential directions of \(I_E\) in
filtration stage one (weights at least two), including sums of
homogeneous directions. The normal-closure result is used in both
branches. Here is the proof in dependency order.

1. [BCH](QINilpotent/PaperII/Shared/BCH.lean) records layer two by
   \(w(g)(a)=[a,v(g)]\). [CoordinateQuotients](QINilpotent/PaperII/Shared/CoordinateQuotients.lean)
   constructs the two group quotients by the periods of \((p,w)\) and
   \((p,w,z)\), starting from the coordinate product law through degree three.
   [LeafMetric](QINilpotent/PaperII/Shared/LeafMetric.lean) compares
   a continuous positive homogeneous leaf gauge with ambient distance.
2. [CoordinateBounds](QINilpotent/PaperII/Shared/CoordinateBounds.lean)
   proves local Lipschitz bounds for the coordinates. Along a Lipschitz
   curve based at the identity, the two higher coordinates have zero
   derivative there. [Velocity](QINilpotent/PaperII/Shared/Velocity.lean)
   and [CurveVelocity](QINilpotent/PaperII/Shared/CurveVelocity.lean)
   differentiate the relative product along each horizontal line.
   [ContactProof](QINilpotent/PaperII/Shared/ContactProof.lean) proves
   both contact equations almost everywhere on each line and local
   absolute continuity, using ordinary real differentiation in Mathlib.
3. For a fixed left translation, [Iteration](QINilpotent/PaperII/Shared/Iteration.lean)
   kills invariant projections of the displacement. [LeafAction](QINilpotent/PaperII/Shared/LeafAction.lean)
   and [AffineLeaf](QINilpotent/PaperII/Shared/AffineLeaf.lean) treat the
   affine branch. [Contact](QINilpotent/PaperII/Shared/Contact.lean),
   [LineIntegration](QINilpotent/PaperII/Shared/LineIntegration.lean),
   [HorizontalBounds](QINilpotent/PaperII/Shared/HorizontalBounds.lean) and
   [ShiftDerivatives](QINilpotent/PaperII/Shared/ShiftDerivatives.lean)
   give the cancellations, passage to all lines and invariant derivatives.
   [Vanishing](QINilpotent/PaperII/Shared/Vanishing.lean) and
   [Translation](QINilpotent/PaperII/Shared/Translation.lean) show that
   the horizontal displacement vanishes and determine the remaining
   coordinates up to the translation parameters.
4. [Increments](QINilpotent/PaperII/Shared/Increments.lean) passes to
   right increments, using the induction hypothesis for the commutator.
   [Weights](QINilpotent/PaperII/Shared/Weights.lean) and
   [MotionLine](QINilpotent/PaperII/Shared/MotionLine.lean) prove additivity,
   determine the weights and identify the parameters by differentiation
   at one point. See [the calculation](REPAIRS.md#translation-parameters-in-redshift).
5. [Grading](QINilpotent/PaperII/Shared/Grading.lean) splits off the
   initial homogeneous term of a line in a closed dilation-invariant
   subgroup. [LayerInduction](QINilpotent/PaperII/Shared/LayerInduction.lean)
   and [ShiftGroup](QINilpotent/PaperII/Shared/ShiftGroup.lean) supply the
   higher commutator hypothesis by descending induction. This completes
   [ShiftComparison](QINilpotent/PaperII/Shared/ShiftComparison.lean).
   [BracketComparison](QINilpotent/PaperII/Shared/BracketComparison.lean)
   and [TranslationTheorem](QINilpotent/PaperII/Shared/TranslationTheorem.lean)
   finish the comparison. [StableComparison](QINilpotent/PaperII/Shared/StableComparison.lean)
   supplies the shift input to `stable_space`.

[Kernel](QINilpotent/PaperII/Carnot/Kernel.lean) identifies the two
quotients. In logarithmic coordinates the kernels are \(W_c\) plus the
layers of weights at least three and four respectively.
[Comparison](QINilpotent/PaperII/Carnot/Comparison.lean) recovers the
bracket formula in the original Lie algebra. The affine leaf hypothesis
uses the restricted metric, equivalent to the intrinsic homogeneous
distance by the leaf gauge comparison. The chosen differential is
specified by its rescaling limit, grading and first block.

### Paper II §2, minimal horizontal rank

[`Truncation.irreducible`](QINilpotent/PaperII/Weak/Criterion.lean)
is a conditional proof of the invariant-subspace conclusion of
red:minimal. It starts with a nonidentity normalised bilipschitz map,
zero first kernel, an identity block at the identity, and almost-everywhere
blocks preserving E and intertwining the triple tensor. It concludes
\(E=0\) or \(E=V\). [Irreducible](QINilpotent/PaperII/Minimal/Irreducible.lean) proves
the lower-rank input from the induction hypothesis. The polynomial
criterion is proved from the geometric data.

* **Lower-rank quotients.** [LeafTensor](QINilpotent/PaperII/Shared/LeafTensor.lean)
  shows that on a stable space F the restricted first and common kernels
  agree. When \(D_F\ne F\), quotienting gives zero first kernel and a
  nonzero triple in strictly smaller horizontal dimension for proper F.
  [QuotientMetric](QINilpotent/PaperII/Shared/QuotientMetric.lean) constructs
  the metric on a closed normal quotient with its quotient topology and
  proves both inherited Lipschitz bounds. [LeafQuotient](QINilpotent/PaperII/Shared/LeafQuotient.lean)
  proves preservation of the kernel from the leaf blocks, descends the
  bilipschitz map and pulls back the affine formula. [Smaller](QINilpotent/PaperII/Carnot/Smaller.lean) proves this
  affine formula from minimality using the stratified models above.
  [Block](QINilpotent/PaperII/Carnot/Block.lean) derives preservation of
  the tensor from any graded blow-up. Differentiation applies on the
  leaf with its restricted metric.
* **Polynomial criterion.** [InvariantReduction](QINilpotent/PaperII/Shared/InvariantReduction.lean)
  starts with any nonzero proper invariant E. It proves that the span U of
  the displacement satisfies \(T(U,V,U)=0\).
  [LinearSystem](QINilpotent/PaperII/Shared/LinearSystem.lean) deduces the
  two linear equations and computes the commutator of iterated horizontal
  derivatives. [Characters](QINilpotent/PaperII/Shared/Characters.lean)
  proves triviality of the character kernel at every nonzero complex
  functional. [Regular](QINilpotent/PaperII/Weak/Regular.lean) embeds
  continuous functions in the test dual using right Haar measure.
  [Integration](QINilpotent/PaperII/Weak/Integration.lean) and
  [Contact](QINilpotent/PaperII/Weak/Contact.lean) turn derivatives along
  lines into the weak equations and prove truncation of all mixed words.
  [Liouville](QINilpotent/PaperII/Weak/Liouville.lean) proves constancy
  of each horizontal increment using bounded test pairings. This yields
  `polynomial_criterion` with degree one in the dilation parameter.
  The proof works directly for global Lipschitz solutions. [PolynomialRays](QINilpotent/PaperII/Shared/PolynomialRays.lean)
  proves that polynomiality of the displacement along each ray suffices
  for vanishing by growth and normalisation.
  [Lifting](QINilpotent/PaperII/Shared/Lifting.lean) then proves that the
  map is the identity by applying the coset argument to single lines.

[Essential](QINilpotent/PaperII/Minimal/Essential.lean) proves the
essential-range choice from second countability and shows how it changes
under the normalisation. [Normalise](QINilpotent/PaperII/Minimal/Normalise.lean)
and [Example](QINilpotent/PaperII/Minimal/Example.lean) prove that the
new map fixes the identity and has the identity block there and in its
essential range. [Automorphism](QINilpotent/PaperII/Minimal/Automorphism.lean)
constructs the full group of first blocks and proves its irreducibility.
[Affinity](QINilpotent/PaperII/Minimal/Affinity.lean) identifies affinity
of the first projection with translation followed by a graded automorphism.
[Rank](QINilpotent/PaperII/Minimal/Rank.lean) selects an example by strong
induction. Its field `lower` rules out any failure of smaller horizontal
rank. The step condition is expressed by nonvanishing of the triple.

### Paper II §2, the full contact equations

[FiniteSeries](QINilpotent/Common/FiniteSeries.lean) and
[InverseDexp](QINilpotent/Common/InverseDexp.lean) prove the terminating
operator series in any central filtration.
[RelativeVelocity](QINilpotent/Common/RelativeVelocity.lean) computes the
logarithmic derivative of the displacement between two curves.
[Velocity](QINilpotent/PaperII/Contact/Velocity.lean) gives red:contact
for locally Lipschitz self-maps along each horizontal line at almost
every parameter. [Low](QINilpotent/PaperII/Contact/Low.lean) computes
the coefficients in degrees two and three.
[Integration](QINilpotent/PaperII/Contact/Integration.lean) differentiates
an integral against a moving compact test in two ways. This gives
[weak_contact, weak_second and weak_third](QINilpotent/PaperII/Contact/Weak.lean),
including integrability against every test.

### Paper II §3, smoothing

* [ProductError](QINilpotent/Common/ProductError.lean) proves that the
  nonlinear part of the logarithmic product improves agreement by one
  term of the central filtration. [Barycentre](QINilpotent/Common/Barycentre.lean)
  and [Centre](QINilpotent/Common/Centre.lean) give existence, uniqueness
  and naturality of the centre of mass by a finite iteration.
* [Dimension](QINilpotent/PaperII/Volume/Dimension.lean) computes the
  Jacobian \(r^Q\) in a homogeneous basis. [Mollifier](QINilpotent/PaperII/Mean/Mollifier.lean)
  constructs an even non-negative test of mass one in any identity
  neighbourhood. [Covariance](QINilpotent/PaperII/Mean/Covariance.lean)
  proves exact rescaling and preservation of continuous homomorphisms.
  [Equation](QINilpotent/PaperII/Mean/Equation.lean) identifies the
  result with the unique solution of red:mean.
* [Smooth](QINilpotent/PaperII/Mean/Smooth.lean) proves joint smoothness
  in logarithmic scale and position for continuous input. In
  [Jet](QINilpotent/Common/Jet.lean), differentiating the finite iteration
  yields another iteration of the same kind. Thus a single estimate
  gives [bounds and differences](QINilpotent/PaperII/Mean/Estimates.lean)
  at every fixed order. The right hand side for differences is the
  integral of the error in logarithmic coordinates on a compact set.
* [Convergence](QINilpotent/PaperII/Mean/Convergence.lean),
  [Limits](QINilpotent/PaperII/Mean/Limits.lean) and
  [Displacement](QINilpotent/PaperII/Mean/Displacement.lean) give
  convergence of the rescaled jets at every Pansu point and the local
  \(O(t)\) estimate. [Pullback](QINilpotent/PaperII/Mean/Pullback.lean)
  proves local \(L^1\) convergence for continuous coefficients of
  output weight at least the input weight. The estimates apply to
  locally Lipschitz self-maps defined on the whole group.

### Paper II §3, divergence

* [Complex](QINilpotent/PaperII/Forms/Complex.lean) identifies the
  differential of an invariant form with the Chevalley–Eilenberg
  bracket sum. [Naturality](QINilpotent/PaperII/Forms/Naturality.lean)
  proves compatibility with smooth pullback. Chains are modelled by
  the dual of the space of alternating forms.
* [Stokes](QINilpotent/PaperII/Forms/Stokes.lean) integrates a smooth
  derivative on a cycle. [Divergence](QINilpotent/PaperII/Forms/Divergence.lean)
  passes to the limit one weight at a time. [Sides](QINilpotent/PaperII/Forms/Sides.lean)
  specialises the resulting formula to either a source or a target test.
* [Haar](QINilpotent/PaperII/Shared/Haar.lean) bounds the volume of the
  image of any set under a map Lipschitz on that set. [Density](QINilpotent/PaperII/Volume/Density.lean)
  obtains both bounds on the Radon–Nikodym derivative, everywhere for
  the chosen representative. [Target](QINilpotent/PaperII/Forms/Target.lean)
  completes red:closed and proves local boundedness and measurability
  of the resulting vector field.
* [Unimodular](QINilpotent/PaperII/Forms/Unimodular.lean) proves that
  all invariant forms of codimension one are closed. The bracket of
  two homogeneous basis vectors belongs to a layer strictly above both.
  [Adjugate](QINilpotent/PaperII/Forms/Adjugate.lean) identifies
  contraction with column replacement, including on singular matrices.
  [Covariance](QINilpotent/PaperII/Cofactor/Covariance.lean) proves that
  adjugation preserves commutation with dilations.
* [Chain](QINilpotent/PaperII/Cofactor/Chain.lean) proves the ordinary
  directional formula at every Pansu point by lifting the velocity
  of the projection. [Piola](QINilpotent/PaperII/Cofactor/Piola.lean)
  gives source divergence and the signed image identity against test
  derivatives. [Centre](QINilpotent/PaperII/Cofactor/Centre.lean) and
  [NullPreimage](QINilpotent/PaperII/Cofactor/NullPreimage.lean) give
  red:center and a countable cover by sets with Lipschitz inverse.

### Paper II §3, orientation

Degree one is understood via the ordinary smooth degree integral in
exponential coordinates, normalised by a target test of mass one.

* [Homotopy](QINilpotent/PaperII/Degree/Homotopy.lean) proves homotopy
  invariance for the smooth integral. Pull back a top form to the
  cylinder and evaluate closedness on the time vector and a spatial
  frame. All spatial derivatives integrate to zero by parts.
* [Comparison](QINilpotent/PaperII/Degree/Comparison.lean) identifies
  the Pansu signed integral with the ordinary integral for every
  smooth approximation sufficiently close where the source cut-off
  varies. [Invariance](QINilpotent/PaperII/Degree/Invariance.lean)
  proves invariance for a jointly continuous, uniformly proper family
  of locally Lipschitz maps. [Rescaling](QINilpotent/PaperII/Degree/Rescaling.lean)
  also proves stability of each test integral when the maps converge
  locally uniformly with a common bound on the inverse images.
* [Tangent](QINilpotent/PaperII/Degree/Tangent.lean) compares a
  bilipschitz map with its rescalings at each Pansu point. Their
  degrees agree with the determinant sign of the limiting automorphism.
  [Orientation](QINilpotent/PaperII/Degree/Orientation.lean) applies
  the proper isotopy of the conjugates. These arguments include
  dimension zero. No topological degree theorem is assumed.

### Energy criterion

* [Global](QINilpotent/PaperII/Energy/Global.lean) proves the descent
  through the central filtration. [Restrictions](QINilpotent/PaperII/Energy/Restrictions.lean)
  also proves the version with a prescribed right coset. The inner
  coset factors cancel when the two blocks are composed.
* [Zoom](QINilpotent/PaperII/Energy/Zoom.lean) and
  [Class](QINilpotent/PaperII/Energy/Class.lean) show that the full
  Pansu field transforms as required, preserving both the degree and
  the subgroup constraint. [Iteration](QINilpotent/PaperII/Energy/Iteration.lean)
  iterates a contraction of the bound on the entire large-radius tail
  of the squared energy times the radius squared. [Flat](QINilpotent/PaperII/Energy/Flat.lean)
  proves the translation assertion once the horizontal block is the
  identity almost everywhere.
* [Criterion](QINilpotent/PaperII/Energy/Criterion.lean) combines the
  two local estimates to obtain bounded-displacement rigidity, using
  the operator norm on the first stratum. The proofs of the two
  estimates are described below.

* [Averaging](QINilpotent/PaperII/Energy/Averaging.lean) and
  [Absorption](QINilpotent/PaperII/Energy/Absorption.lean) replace a
  separated covering by integration over the centres. [Hole](QINilpotent/PaperII/Energy/Hole.lean)
  carries out the geometric iteration. [Caccioppoli](QINilpotent/PaperII/Energy/Caccioppoli.lean)
  obtains the two-ball inequality from the one with fixed enlargement.
* [Localised](QINilpotent/PaperII/Energy/Localised.lean) and
  [WeakGradient](QINilpotent/PaperII/Energy/WeakGradient.lean) compute
  the derivative after a smooth cut-off. [Reduction](QINilpotent/PaperII/Energy/Reduction.lean)
  applies the weak projected estimate of §2 and the preceding
  absorption step. This reduces the first local estimate to the
  projected inequality just after red:scale.

* [Words](QINilpotent/PaperII/Paths/Words.lean) gives uniformly
  bounded horizontal paths on each ball. [Gronwall](QINilpotent/PaperII/Paths/Gronwall.lean)
  and [Walk](QINilpotent/PaperII/Paths/Walk.lean) give the squared
  integral estimate along such a path, using Fubini over its initial
  points. [Control](QINilpotent/PaperII/Paths/Control.lean) applies
  the contact equation, both in full and with the first layer removed.
* [Endpoints](QINilpotent/PaperII/Paths/Endpoints.lean) proves the
  endpoint estimate for the normalised maps at all positive scales.
  [Normalisation](QINilpotent/PaperII/Paths/Normalisation.lean) proves
  red:zero and the compactness normalisation by a single target
  translation. The proof uses the same fixed enlargement for all
  maps with the given Lipschitz bound.

* [Window](QINilpotent/PaperII/JetComparison/Window.lean) estimates
  the first jet at the identity by the squared relative logarithm
  on a fixed ball. [Normal](QINilpotent/PaperII/JetComparison/Normal.lean)
  proves the uniform bounds and the squared integral estimate for
  both normalised derivatives in red:jets. [Fixed](QINilpotent/PaperII/JetComparison/Fixed.lean)
  proves the remaining displacement bounds and, for fixed width, a
  pointwise estimate for both the displacement and the departure of
  the full left differential from the identity. This last form is
  convenient for the Taylor remainder. The normalisation radius is
  enlarged to contain the chosen mollifier window.

* [Cartan variation](QINilpotent/PaperII/Cartan/Flux.lean) checks the identity for every real linear combination of the equal-weight cycle and cocycle coefficients in red:ce, with constants. The time contraction and its sign follow by evaluating the cylinder exterior derivative, then applying Stokes to the cycle. The rank-one derivative of a minor is the wedge with the inserted form. [Diagonal](QINilpotent/PaperII/Cartan/Diagonal.lean) shows that the derivative at the identity sees only diagonal blocks.
* [Change of scale](QINilpotent/PaperII/Scale/Rate.lean) proves red:scale for the actual means. [Integrated estimate](QINilpotent/PaperII/Scale/Integration.lean) passes to width zero and gives an arbitrarily small multiple of the energy plus a fixed multiple of the log displacement mass for the remainder. The sign of the linear term in this file includes the integration by parts. The next step estimates the first variation separately.

* [Linearised contact](QINilpotent/PaperII/Variation/Leibniz.lean) proves the commutator identity, upper component vanishing and the graded derivation property for distributions. [Duality](QINilpotent/PaperII/Variation/Duality.lean) passes estimates through this exact calculation by annihilating the subspace of scalar families bounded by the error. The finite-dimensional extension of a scalar functional is now shared with Paper I in [VectorFunctional](QINilpotent/Common/VectorFunctional.lean).
* [First variation](QINilpotent/PaperII/Variation/Estimate.lean) proves red:variation given stationarity on graded derivations, with cost the product of the square roots of displacement mass and energy. [TestBound](QINilpotent/PaperII/Variation/TestBound.lean) combines the two variations and red:zero to control the test integral by an arbitrarily small multiple of the energy plus a fixed multiple of the squared horizontal offset.

* [Graded automorphisms](QINilpotent/PaperII/Automorphisms/Graph.lean) integrates bracket-preserving linear maps by applying the subalgebra result to a graph. [Stationarity](QINilpotent/PaperII/Automorphisms/Stationary.lean) derives vanishing on graded derivations from red:538 by exponentiation and a local minimum. The identity component is taken in the space of first blocks with the operator topology.
* [Caccioppoli estimate](QINilpotent/PaperII/Automorphisms/Caccioppoli.lean) proves red:caccioppoli from red:538 with the subgroup restriction. The bound is stated in Euclidean matrix coordinates with the reciprocal positive constant on the right. The proof checks the block and inverse bounds, realisation of the full differential and the orientation condition at Pansu points.

* [Polynomial](QINilpotent/PaperII/Decay/Polynomial.lean) applies the finite-type theorem to the first three layers of the linearised contact equation. [Moments](QINilpotent/PaperII/Decay/Moments.lean) gives finitely many polynomial moments controlling all horizontal solutions. [Vanishing](QINilpotent/PaperII/Decay/Vanishing.lean) proves a quadratic bound on tests killing these moments, by the same annihilator argument as in the first variation.
* [Interpolation](QINilpotent/PaperII/Decay/Interpolation.lean) separates the uniform leading term from the test-dependent remainder. [Uniform](QINilpotent/PaperII/Decay/Uniform.lean) passes to a compact family of translated mollifiers. [Translation](QINilpotent/PaperII/Decay/Translation.lean) and [Averaging](QINilpotent/PaperII/Decay/Averaging.lean) control the squared smoothing error by the energy times the square of the width.
* [Oscillation](QINilpotent/PaperII/Decay/Oscillation.lean) takes the width small relative to the radius and the volume. [Rescale](QINilpotent/PaperII/Decay/Rescale.lean) checks red:decay in the stronger form of a positive energy threshold for each sufficiently small radius. [Criterion](QINilpotent/PaperII/Decay/Criterion.lean) assembles both energy criteria. [Coercivity.red_test](QINilpotent/PaperII/Coercivity/Growth.lean) connects the construction of the tests to these criteria.

### Adapted metric, Paper II §6

This lemma is used from §4 onwards. The proof minimises the norm
of the Plücker vector as in the draft. The midpoint inequality
allows a shorter compactness argument, recorded in [REPAIRS](REPAIRS.md).

* [Minimum](QINilpotent/PaperII/Adapted/Minimum.lean) proves attainment from the midpoint comparison by maximising the kernel of a limiting operator. [Polar](QINilpotent/PaperII/Adapted/Polar.lean) constructs the self-adjoint logarithm of the Gram operator by the spectral theorem. [Action](QINilpotent/PaperII/Adapted/Action.lean) establishes the comparison by Cauchy–Schwarz. [Fixed](QINilpotent/PaperII/Adapted/Fixed.lean) checks the equality case for the full flow.
* [Operations](QINilpotent/PaperII/Adapted/Operations.lean) and [Exterior](QINilpotent/PaperII/Adapted/Exterior.lean) construct smooth adjoint-preserving representations. [Plucker](QINilpotent/PaperII/Adapted/Plucker.lean) recovers the subspace from a line, including degree zero. [Stabiliser](QINilpotent/PaperII/Adapted/Stabiliser.lean) supplies the metric for irreducible stabilisers containing the positive scalars.
* [Words](QINilpotent/PaperII/Adapted/Words.lean) evaluates tensor words in the given Lie algebra. [Relations](QINilpotent/PaperII/Adapted/Relations.lean) identifies the stabiliser of the full kernel with the actual horizontal automorphism group by Jacobi and integration of Lie automorphisms. [Frame](QINilpotent/PaperII/Adapted/Frame.lean) transports the result back to any horizontal space. The homogeneous group distance stays fixed.

* [Closed](QINilpotent/PaperII/MatrixGroup/Closed.lean) proves relative closedness of the full horizontal group using the relation space. [Tangent](QINilpotent/PaperII/MatrixGroup/Tangent.lean) and [Transverse](QINilpotent/PaperII/MatrixGroup/Transverse.lean) identify infinitesimal directions via the product limit and rule out small transverse logarithms. [Parametrise](QINilpotent/PaperII/MatrixGroup/Parametrise.lean) proves the local product principle by the inverse function theorem.
* [Generation](QINilpotent/PaperII/MatrixGroup/Generation.lean) passes to the identity component. [Linear](QINilpotent/PaperII/MatrixGroup/Linear.lean) extends linear conditions from a neighbourhood to that component by differentiating in the span of the neighbourhood and summing the exponential series.
* [Bracket](QINilpotent/PaperII/MatrixGroup/Bracket.lean), [Compact](QINilpotent/PaperII/MatrixGroup/Compact.lean) and [Polar](QINilpotent/PaperII/MatrixGroup/Polar.lean) treat commutators, orthogonal subgroups, skew directions and polar factorisation. [Intermediate](QINilpotent/PaperII/MatrixGroup/Intermediate.lean) proves the assertions about subgroups containing the identity component before red:ray.

* [Trace](QINilpotent/PaperII/Roots/Trace.lean), [Dual](QINilpotent/PaperII/Roots/Dual.lean) and [Ideals](QINilpotent/PaperII/Roots/Ideals.lean) give the trace form, identification of weights with vectors, and complementary commuting ideals. [Derived](QINilpotent/PaperII/Roots/Derived.lean) proves the centre decomposition and perfectness. [Torus](QINilpotent/PaperII/Roots/Torus.lean) constructs the maximal symmetric commuting subspace and its central splitting.
* [Weights](QINilpotent/PaperII/Roots/Weights.lean), [Horizontal](QINilpotent/PaperII/Roots/Horizontal.lean) and [Adjoint](QINilpotent/PaperII/Roots/Adjoint.lean) give simultaneous decompositions with linear weights. The operator norm stays fixed, with the Frobenius scalar product used algebraically for diagonalisation. [Regular](QINilpotent/PaperII/Roots/Regular.lean) handles extra weights and the centraliser of a regular element. [Neutral](QINilpotent/PaperII/Roots/Neutral.lean) and [Triangular](QINilpotent/PaperII/Roots/Triangular.lean) give the direct sums. [Norm](QINilpotent/PaperII/Roots/Norm.lean) checks both identities in red:norm.

* [Normaliser](QINilpotent/PaperII/Roots/Normaliser.lean) and [Chamber](QINilpotent/PaperII/Roots/Chamber.lean) identify the compact chamber stabiliser by closed conditions on two subspaces. [Stationary](QINilpotent/PaperII/Roots/Stationary.lean) checks red:second and [Maximum](QINilpotent/PaperII/Roots/Maximum.lean) uses only variations needed under the later constraint. [Components](QINilpotent/PaperII/Roots/Components.lean) supplies a representative in each component and the factorisation for any subgroup containing the identity component.

* For red:orbit, [Highest](QINilpotent/PaperII/Orbit/Highest.lean) treats the top horizontal spaces. [Factors](QINilpotent/PaperII/Orbit/Factors.lean) gives both local product orders. [Blocks](QINilpotent/PaperII/Orbit/Blocks.lean) proves red:compression and vanishing of the cross terms. [Spanning](QINilpotent/PaperII/Orbit/Spanning.lean) proves orthogonal direct sum and [Translates](QINilpotent/PaperII/Orbit/Translates.lean) gives the transitive permutation action.
* [Extension](QINilpotent/PaperII/Orbit/Extension.lean) proves existence and uniqueness on the cyclic spaces, including product and adjoint compatibility. [Trivial](QINilpotent/PaperII/Orbit/Trivial.lean) proves the non-vanishing assertion of red:orbit. If the weight vanished, all translates would be invariant and every raising operator would kill the whole horizontal space.

* [Saturation](QINilpotent/PaperII/Orbit/Saturation.lean) proves the compact lifting principle, and [CompactOrbit](QINilpotent/PaperII/Orbit/CompactOrbit.lean) gives the first equality of red:chart. [Contraction](QINilpotent/PaperII/Orbit/Contraction.lean) and [Limit](QINilpotent/PaperII/Orbit/Limit.lean) prove the limit on the cyclic space by linearity. [Chart](QINilpotent/PaperII/Orbit/Chart.lean) checks both directions of the transverse chart equality.

* [Representations](QINilpotent/PaperII/Representation/Basic.lean), [Differential](QINilpotent/PaperII/Representation/Differential.lean) and [Weights](QINilpotent/PaperII/Representation/Weights.lean) check the infinitesimal calculus. [Ray](QINilpotent/PaperII/Representation/Ray.lean) proves compact lifting. [Antipode](QINilpotent/PaperII/Representation/Antipode.lean) and [Constraint](QINilpotent/PaperII/Representation/Constraint.lean) justify both constrained variations. [Coefficients](QINilpotent/PaperII/Representation/Coefficients.lean) gives proportionality on the component and [Limit](QINilpotent/PaperII/Representation/Limit.lean) proves contraction to the highest line.

* [Chains](QINilpotent/PaperII/Homology/Chains.lean) and [Quotient](QINilpotent/PaperII/Homology/Quotient.lean) construct the representation on homogeneous homology. [Projector](QINilpotent/PaperII/Homology/Projector.lean) splits the weights by interpolation at dilation by two. [Exact](QINilpotent/PaperII/Homology/Exact.lean) and [Class](QINilpotent/PaperII/Homology/Class.lean) prove that the class map is equivariant and onto with precisely the homogeneous boundaries as kernel. [Coefficients](QINilpotent/PaperII/Homology/Coefficients.lean) identifies minors in both directions. [Realisation](QINilpotent/PaperII/Homology/Realisation.lean) treats every linear combination, including constants, as a single coefficient.

* [Domination](QINilpotent/PaperII/Detection/Domination.lean) and [Fixed](QINilpotent/PaperII/Detection/Fixed.lean) prove the reduction from the second criterion of red:test to a compact fixed vector in a direct sum. [Leading](QINilpotent/PaperII/Detection/Leading.lean), [Raising](QINilpotent/PaperII/Detection/Raising.lean) and [Witness](QINilpotent/PaperII/Detection/Witness.lean) construct the ray and its functional. [Eigenlines](QINilpotent/PaperII/Detection/Eigenlines.lean) proves commutation by differentiating in one eigenspace. [Factor](QINilpotent/PaperII/Detection/Factor.lean) constructs the perfect ideal and [Centraliser](QINilpotent/PaperII/Detection/Centraliser.lean) excludes complex matrices of rank one.

* [Comparison](QINilpotent/PaperII/Coercivity/Comparison.lean) reduces each common kernel to finitely many constraints. [Tests](QINilpotent/PaperII/Coercivity/Tests.lean) and [Horizontal](QINilpotent/PaperII/Coercivity/Horizontal.lean) transfer the resulting estimates to the projected gradient. [Criterion](QINilpotent/PaperII/Coercivity/Criterion.lean) applies red:normalenergy. [Moved](QINilpotent/PaperII/Coercivity/Moved.lean) states the first test on cycles modulo boundaries and checks equivalence with infinitesimal motion. [Growth](QINilpotent/PaperII/Coercivity/Growth.lean) proves both conclusions.

* [Euler](QINilpotent/PaperII/Euler/Exterior.lean) computes the determinant from the principal minors and identifies the exterior power with the dual of the space of forms. [Projection](QINilpotent/PaperII/Euler/Projection.lean) averages scalar matrix coefficients. [Rank](QINilpotent/PaperII/Euler/Rank.lean) counts fixed classes in the quotient by boundaries and proves existence of fixed cycle representatives. [Components](QINilpotent/PaperII/Euler/Components.lean) takes homogeneous parts without losing invariance. [Plane](QINilpotent/PaperII/Euler/Plane.lean) uses the spectral decomposition of the sum of an isometry and its adjoint for the [averaged scalar product](QINilpotent/PaperII/Euler/Metric.lean).

* [Retract](QINilpotent/PaperII/Retract/Extension.lean) extends horizontal limits continuously using the tensor words. [Embedding](QINilpotent/PaperII/Retract/Embedding.lean) and [Injection](QINilpotent/PaperII/Retract/Injection.lean) give the graded retraction and homology injection whenever a horizontal projection belongs to the closure of the full group. [Contraction](QINilpotent/PaperII/Retract/Contraction.lean), [Splitting](QINilpotent/PaperII/Retract/Splitting.lean) and [Strata](QINilpotent/PaperII/Retract/Strata.lean) verify this on any exposed face and identify the extremal spaces stratum by stratum. [Class](QINilpotent/PaperII/Retract/Class.lean) carries an arbitrary fixed class of positive degree to a surviving homogeneous class in the ambient algebra.

* [Carried](QINilpotent/PaperII/Face/Carried.lean) and [Class](QINilpotent/PaperII/Face/Class.lean) identify the scalar and compact stabiliser actions on the image of the class. [Raising](QINilpotent/PaperII/Face/Raising.lean) and [Ray](QINilpotent/PaperII/Face/Ray.lean) separate the two kinds of root relative to the exposing direction, and prove non-negativity on chamber representatives. [TopWeight](QINilpotent/PaperII/Face/TopWeight.lean) checks the highest-space case.

* [Stabiliser](QINilpotent/PaperII/Face/Stabiliser.lean), [LeafAction](QINilpotent/PaperII/Face/LeafAction.lean) and [Euler](QINilpotent/PaperII/Face/Euler.lean) apply the bracket test on the leaf using probability Haar measure. [Parity](QINilpotent/PaperII/Face/Parity.lean) forces even weight. [Bound](QINilpotent/PaperII/Face/Bound.lean) uses the singular projection to obtain the strict inequality on any exposed line. [Interior](QINilpotent/PaperII/Face/Interior.lean) and [Normaliser](QINilpotent/PaperII/Face/Normaliser.lean) complete the argument for the leading weight. [Criterion](QINilpotent/PaperII/Face/Criterion.lean) proves the supporting-hyperplane version. [Separation](QINilpotent/PaperII/Face/Separation.lean) proves the finite-polytope assertion from convexity and extremality.

* [Recognition of a coset assignment](QINilpotent/PaperII/Assignment/Recognition.lean) permits overlapping candidates. [Flow lines](QINilpotent/PaperII/Assignment/Lines.lean) give pointwise inclusion on the essential support. [Comparison](QINilpotent/PaperII/Assignment/Intersection.lean) uses positivity of Haar measure in a leaf to separate distinct supports.
* [Local test pairings](QINilpotent/PaperII/Weak/LocalPairing.lean) now serve both the Sobolev argument and [invariance along a flow](QINilpotent/PaperII/Assignment/Flow.lean). [Detection](QINilpotent/PaperII/Assignment/Detection.lean) passes from the divergence identity to assignment invariance. [LeafTest](QINilpotent/PaperII/Assignment/LeafTest.lean) verifies the hypotheses using one volume cycle and the coordinate retraction.

* [Symmetric centre](QINilpotent/PaperII/Centre/Transitive.lean) proves transitivity on the joint eigenspaces and the common trace norm of their weights. The trace dual [exposes](QINilpotent/PaperII/Centre/Projection.lean) one eigenspace at a time. [Scalar action or lines](QINilpotent/PaperII/Centre/Lines.lean) applies red:retract to the minimal example. The underlying simultaneous diagonalisation and projection limit now work for any commuting symmetric subspace in the Lie algebra.

* [Bigrading](QINilpotent/PaperII/Bigrading/Plane.lean) separates right-nested words by one automorphism with horizontal eigenvalues 2 and 3. It constructs a homogeneous basis and checks the dimension counts, the swap and the non-zero triple. The [coefficient calculation](QINilpotent/PaperII/Parity/Corner.lean) works over the integers. In the exceptional case the [Jacobi induction](QINilpotent/PaperII/Cubic/Relations.lean) and [list of surviving degrees](QINilpotent/PaperII/Bigrading/Shape.lean) give each multiplicity, including the possible last odd layer.

* The [exterior basis](QINilpotent/PaperII/Character/Exterior.lean) identifies each Euler coefficient with an alternating sum on the corresponding weight spaces. [Cancellation](QINilpotent/PaperII/Character/Cancellation.lean) and [homogeneous representatives](QINilpotent/PaperII/Character/Representative.lean) turn a non-zero coefficient away from the origin into a cycle outside the boundary space. The [signed substitutions](QINilpotent/PaperII/Character/Signs.lean) and [pure swap](QINilpotent/PaperII/Character/Swap.lean) are proved from the original hypotheses.
* The [two homology coefficients](QINilpotent/PaperII/Character/Table.lean), volume and horizontal trace yield a [single estimate on both components](QINilpotent/PaperII/Two/Estimate.lean). [The resulting test](QINilpotent/PaperII/Two/Test.lean) controls the full squared distance in the two-axis basis. The proof works with arbitrary lengths of the generators and gives the constants explicitly.

* For red:compact, [centrality](QINilpotent/PaperII/Compact/Central.lean), [the scalar estimate](QINilpotent/PaperII/Compact/Scalar.lean) and [the reduction to lines](QINilpotent/PaperII/Compact/Lines.lean) handle the case of one symmetric central weight and identify the remaining case.

* [Graded subalgebra volumes](QINilpotent/PaperII/FlagVolume/Cycle.lean) and [closed forms on the quotient vector space](QINilpotent/PaperII/FlagVolume/Closed.lean) supply the cycle and form for the second half of red:compact. [Recognition](QINilpotent/PaperII/FlagVolume/Recognition.lean) proves that a non-zero horizontal space with finite orbit is the whole first layer if it admits the two complementary graded spaces of [Splitting](QINilpotent/PaperII/FlagVolume/Hit.lean). A [finite spanning family of transported cycles](QINilpotent/PaperII/FlagVolume/Finite.lean) suffices.

* [Spectral splitting](QINilpotent/PaperII/Cut/Selection.lean) reduces the complementary subalgebra conditions to two layers. The [maximal sum](QINilpotent/PaperII/Pairs/Peak.lean) and [recognition of its endpoints](QINilpotent/PaperII/Pairs/Matching.lean) show that every non-zero pair has this sum. A [non-zero triple](QINilpotent/PaperII/Pairs/Independent.lean) gives an independent pair. [Recognition applied to that pair](QINilpotent/PaperII/Pairs/Single.lean) leaves just two lines, with the [independent scalings and swap](QINilpotent/PaperII/Pairs/Monomial.lean) needed by red:two.

* [Two-forms](QINilpotent/PaperII/Relation/Area.lean) and [contractions](QINilpotent/PaperII/Relation/Support.lean) model complex bivectors by complex-valued real linear functionals on real two-forms. [Cancellation](QINilpotent/PaperII/Relation/Cancellation.lean) uses preservation of brackets, and the [two-test identity](QINilpotent/PaperII/Relation/Stokes.lean) and [inverse approximation](QINilpotent/PaperII/Relation/Limit.lean) give the weak equation. The support condition is checked on contractions by real covectors, whose complex span gives all contractions.
* For a [single direction](QINilpotent/PaperII/Relation/Constant.lean) the assignment argument works for pairwise disjoint candidates. A [measurable scalar](QINilpotent/PaperII/Relation/Indicator.lean) read from any non-zero vector in the source summand identifies the target. [Noncommutation in every subspace](QINilpotent/PaperII/Relation/Noncommuting.lean) proves the first implication in red:span.

* The first part of mult:leaf is proved in [Leaf.mult_leaf_one](QINilpotent/PaperII/Leaf/First.lean). [The atlas](QINilpotent/PaperII/Leaf/Atlas.lean) and [agreement on overlaps](QINilpotent/PaperII/Leaf/Overlap.lean) give a [single measurable weight](QINilpotent/PaperII/Leaf/Factor.lean) for all the faces of one box. [Countably many smooth tests](QINilpotent/PaperII/Leaf/Tests.lean) determine the signed image measure. [Stokes for Lipschitz maps](QINilpotent/PaperII/Leaf/Lipschitz.lean) and [the transfer](QINilpotent/PaperII/Leaf/Transfer.lean) give vanishing of the weighted boundary integral. [Differentiating in the scale](QINilpotent/PaperII/Leaf/Difference.lean) gives weak closedness. We use the Borel structure on planes expressed in terms of frames. Values on dependent frames can be set to zero.


* The second part of mult:leaf is proved in [Leaf.mult_leaf_two](QINilpotent/PaperII/Rows/Conclusion.lean). [The product rule](QINilpotent/PaperII/Rows/Product.lean) and [linearity in one row](QINilpotent/PaperII/Rows/Linear.lean) reduce the approximation to [a single derivative](QINilpotent/PaperII/Rows/Limit.lean). The unweighted identity is a special case of the first part. [Left averaging](QINilpotent/PaperII/Rows/Average.lean), [regularity](QINilpotent/PaperII/Rows/Regular.lean) and [the horizontal chain rule](QINilpotent/PaperII/Rows/Horizontal.lean) supply the approximations to each source coordinate. [Constancy](QINilpotent/PaperII/Rows/Constant.lean) follows by testing the missing direction for each coordinate form.

* [Horizontal flats](QINilpotent/PaperII/Graph/Flat.lean) and [restriction](QINilpotent/PaperII/Graph/Restriction.lean) identify the derivative on almost every leaf. [Fubini](QINilpotent/PaperII/Graph/Fubini.lean) and [a test with a compact parameter factor](QINilpotent/PaperII/Graph/Test.lean) transfer the [weighted equation](QINilpotent/PaperII/Graph/Equation.lean) to the group. The [defect](QINilpotent/PaperII/Graph/Defect.lean) is invariant along the common commuting direction. [Open double cones](QINilpotent/PaperII/Graph/Cone.lean) [detect the event](QINilpotent/PaperII/Graph/Detect.lean) using countably many pairs of covectors. [Transporting the triple](QINilpotent/PaperII/Graph/Simple.lean) and using the [neighbourhood class](QINilpotent/PaperII/Graph/Neighbourhood.lean) give the one direction needed for recognition. Irreducibility of a summand is expressed by generation under the identity component by each of its non-zero vectors.

* [Lowering words](QINilpotent/PaperII/Span/Lower.lean) and [activity](QINilpotent/PaperII/Span/Activity.lean) give the [common exposed face](QINilpotent/PaperII/Span/Barycentre.lean) of generating weights. After [eliminating the symmetric centre up to scalars](QINilpotent/PaperII/Span/Centre.lean), every proper face can be tested using [trace zero](QINilpotent/PaperII/Span/Trace.lean). The [first wall](QINilpotent/PaperII/Span/Single.lean) forces different active sets. [Normalised differences](QINilpotent/PaperII/Span/Slopes.lean) then [expose two generating weights](QINilpotent/PaperII/Span/TwoPeaks.lean). The [commuting plane](QINilpotent/PaperII/Span/Plane.lean) produces a forbidden [edge](QINilpotent/PaperII/Span/LowerEdge.lean). See REPAIRS.md for the shorter geometric argument.

### Restricted roots and exposed subspaces

* [Raising through a power](QINilpotent/PaperII/Strings/Ladder.lean), [termination](QINilpotent/PaperII/Strings/Integrality.lean) and [pairings](QINilpotent/PaperII/Strings/Pairing.lean) apply to both [representations](QINilpotent/PaperII/Strings/Commutators.lean). A [half-turn](QINilpotent/PaperII/Strings/Turn.lean) gives the [reflection](QINilpotent/PaperII/Strings/Reflection.lean) and [transports multiplicities](QINilpotent/PaperII/Strings/Mirror.lean). The [action of the rotations](QINilpotent/PaperII/Strings/Reduced.lean) retains the double-root term. [Integral Cartan numbers and mult:norm](QINilpotent/PaperII/Strings/Cartan.lean), [independence](QINilpotent/PaperII/Diagram/Independent.lean) and [generation](QINilpotent/PaperII/Diagram/Generation.lean) use the positive system of §5.

* [Strict product bound](QINilpotent/PaperII/Edge/Angle.lean), [non-vanishing of the endpoint](QINilpotent/PaperII/Edge/Endpoint.lean), [connectedness of the punctured space](QINilpotent/PaperII/Edge/Parity.lean) and [orthogonality to a double-root bracket](QINilpotent/PaperII/Edge/Double.lean) prove the first multiplicity increase lemma. The parity step only uses non-vanishing, so normalising the parameter along a path is unnecessary.

* [Directions with prescribed values](QINilpotent/PaperII/Parabolic/Directions.lean), [lowering words](QINilpotent/PaperII/Parabolic/Words.lean) and [projection to one weight](QINilpotent/PaperII/Parabolic/Weights.lean) give [mult:face](QINilpotent/PaperII/Parabolic/Piece.lean). [Internal reflections](QINilpotent/PaperII/Parabolic/Symmetry.lean) give the [bottom space](QINilpotent/PaperII/Parabolic/Bottom.lean). [Activity](QINilpotent/PaperII/Parabolic/Activity.lean) proves that each component has a mark and that every simple root space of dimension one is reduced. Generated packages the chamber, a highest weight and the conclusion of red:span.
* [Route](QINilpotent/PaperII/Path/Route.lean) encodes a path without repeated nodes or chords by successively adjoining its first node. The argument needs only these consequences of shortest choice. The [sum](QINilpotent/PaperII/Path/Shape.lean) is obtained by reflection. Its [three levels](QINilpotent/PaperII/Path/Levels.lean) give the [drop even for an intersection](QINilpotent/PaperII/Path/Drop.lean). [Centralisers](QINilpotent/PaperII/Path/Commute.lean) and [the bottom line](QINilpotent/PaperII/Path/Bottom.lean) prove commutativity without classifying the representation. See REPAIRS.md.

* [Slice](QINilpotent/PaperII/Chart/Orbit.lean) gives the common transverse chart of §7 for any exposed face. The [compact orbit argument](QINilpotent/PaperII/Chart/Local.lean) applies to these faces, and [the conclusion for the full group](QINilpotent/PaperII/Loss/Conclusion.lean) uses red:span. See REPAIRS.md for a shorter proof.
* [Losses](QINilpotent/PaperII/Loss/Faces.lean) are weights or their classes modulo the span of the internal simple roots. A [linear slice](QINilpotent/PaperII/Loss/Slice.lean) gives the unipotent coordinates. [The graph formula](QINilpotent/PaperII/Loss/Graph.lean) and [lower row dependence](QINilpotent/PaperII/Loss/Triangular.lean) give short:tri. The [polynomial inverse](QINilpotent/PaperII/Loss/Recover.lean) gives [unique parameters](QINilpotent/PaperII/Loss/Coordinates.lean), including the [highest space](QINilpotent/PaperII/Loss/Highest.lean). Higher Lie layers, the group version of the projection identity and the generic rank and continuation arguments will be addressed as they enter the two proofs.

* In §8 [Admissible.test](QINilpotent/PaperII/Admissible/Divergence.lean) extends the divergence law to locally Lipschitz tests via [horizontal limits](QINilpotent/PaperII/Admissible/Limits.lean). [Localisation](QINilpotent/PaperII/Admissible/Localisation.lean) holds for every bounded Borel multiplier. [Admissible.Law](QINilpotent/PaperII/Admissible/Law.lean) includes the case of the entire group. [Agreement](QINilpotent/PaperII/Admissible/Agreement.lean) identifies horizontal derivatives almost everywhere on any coincidence set.
* [Fibres.cover](QINilpotent/PaperII/Fibres/Windows.lean) supplies countably many pairs of domains and [Fibres.Window.parts](QINilpotent/PaperII/Fibres/Identity.lean) proves both signed integral identities. [Restriction](QINilpotent/PaperII/Fibres/Restriction.lean) to compact target sets and [recovery](QINilpotent/PaperII/Fibres/Recovery.lean) on fibres with one point give an alternative to evaluating the scaled densities.

* [IsPoly](QINilpotent/PaperII/ChartPolynomial/Algebra.lean) expresses polynomiality in logarithmic coordinates. [Frame](QINilpotent/PaperII/ChartPolynomial/Frame.lean) proves preservation by horizontal differentiation. [Analytic](QINilpotent/PaperII/ChartPolynomial/Analytic.lean) and [Preimage](QINilpotent/PaperII/ChartPolynomial/Preimage.lean) prove the null-set assertions used in both branch results.
* [Rank](QINilpotent/PaperII/Moments/Rank.lean) gives the symbol test in arbitrary bases. [The zeroth density](QINilpotent/PaperII/Moments/Zeroth.lean) is constant. [Projection](QINilpotent/PaperII/Moments/Projection.lean) eliminates the unknown parameter before taking signed moments. [First](QINilpotent/PaperII/Moments/First.lean) applies red:module. [The branch](QINilpotent/PaperII/Moments/Branch.lean) uses horizontal agreement to recover the parameter. See REPAIRS.md for this optional variant of red:moment.

* [Separating directions](QINilpotent/PaperII/Separation/Directions.lean) need only span the source. They imply the [symbol condition](QINilpotent/PaperII/Separation/Rank.lean). [Two selections](QINilpotent/PaperII/Separation/Selection.lean) make every coincidence set admissible. [Deleting the overlaps](QINilpotent/PaperII/Separation/Partition.lean) preserves admissibility. See REPAIRS.md for a shorter proof.

* [Invariance of domain](QINilpotent/PaperII/Section/Domain.lean) follows by extending a section and its left inverse from a closed ball, then using the degree integral of §3. [Translation](QINilpotent/PaperII/Section/Translation.lean) to a missed point contradicts a [non-zero local degree](QINilpotent/PaperII/Section/Test.lean). [Lifted word charts](QINilpotent/PaperII/Lifted/Chart.lean) give [relative openness](QINilpotent/PaperII/Lifted/Open.lean) of an invariant set.
* [Polynomial primitives](QINilpotent/Common/Polynomial/Primitive.lean) and [filtration congruence](QINilpotent/PaperII/Integration/Congruence.lean) give [complete solutions](QINilpotent/PaperII/Integration/Primitive.lean), [uniqueness](QINilpotent/PaperII/Integration/Velocity.lean) and [polynomial multiplication](QINilpotent/PaperII/Integration/Product.lean). The [lift](QINilpotent/PaperII/Flow/Complete.lean) has the prescribed projection by uniqueness. The [chain rule](QINilpotent/PaperII/Flow/Chain.lean) gives stationarity, [transport](QINilpotent/PaperII/Flow/Transport.lean) gives invariance on smooth tests, and [injectivity](QINilpotent/PaperII/Flow/Support.lean) gives invariance of the support.

* [Compare the first projections](QINilpotent/PaperII/Planes/Comparison.lean) along a lifted line through any image point. The determinants are [reciprocal polynomials](QINilpotent/PaperII/Planes/Determinant.lean) there. [Limits of good projections](QINilpotent/PaperII/Planes/Available.lean) onto two attained planes suffice by a [volume comparison](QINilpotent/PaperII/Planes/Length.lean). A [constant graph map](QINilpotent/PaperII/Planes/Fixed.lean) makes the flow a right translation, giving [equality with the coset](QINilpotent/PaperII/Planes/Coset.lean). See REPAIRS.md for the variations.

* For red:rows, [measurable recovery](QINilpotent/PaperII/RowCriterion/Measurable.lean) keeps the precise parameter hypothesis. The [finite induction](QINilpotent/PaperII/RowCriterion/Induction.lean) retains a single positive admissible set at each step. [Assembly](QINilpotent/PaperII/RowCriterion/Assemble.lean) and [regularity](QINilpotent/PaperII/RowCriterion/Regular.lean) give the [extension hypotheses](QINilpotent/PaperII/RowCriterion/Eligible.lean) on any transverse leaf.

* [Exponential charts](QINilpotent/PaperII/Generic/Density.lean) and [the determinant test](QINilpotent/PaperII/Generic/Test.lean) give a dense family of [good rotations](QINilpotent/PaperII/Generic/Rotations.lean). The [retraction](QINilpotent/PaperII/RowLeaves/Retraction.lean) and [leafwise Fubini](QINilpotent/PaperII/RowLeaves/Fubini.lean) apply this to almost every leaf. The [comparison at infinity](QINilpotent/PaperII/RowLeaves/Coset.lean) forces a common image plane, which [normalisation](QINilpotent/PaperII/RowLeaves/Common.lean) identifies with the original plane. See REPAIRS.md for the shorter ending.

* [Two orthogonal summands](QINilpotent/PaperII/Reduction/Sides.lean) cut the highest weight space into nonzero pieces by red:span. For an active root the [parameter on either piece](QINilpotent/PaperII/Reduction/Blocks.lean) detects every nonzero operator by red:norm. Thus red:separate would contradict red:rows.

* [Reduction.minimal](QINilpotent/PaperII/Reduction/Minimal.lean) transfers the conclusions through the [change of frame](QINilpotent/PaperII/Reduction/Frame.lean) from the actual least-rank example. The identity block and membership in the essential range are both preserved.

* [Area.finite](QINilpotent/PaperII/Area/Typical.lean), [Area.formula and Area.density](QINilpotent/PaperII/Area/Formula.lean) identify the signed pushforward for bounded Borel weights on relatively compact measurable sets. [Local degree](QINilpotent/PaperII/LocalDegree/Sign.lean) computes the sign at each regular centre by the cut-off argument of §3. No external area formula is used.

* [Counts.of_law](QINilpotent/PaperII/Counts/Zeroth.lean) and [Jumps.criterion](QINilpotent/PaperII/Jumps/Divergence.lean) identify admissibility with constant signed densities on windows. [Line integration](QINilpotent/PaperII/LineArea/Sum.lean) gives exactly the weighted crossing integral needed in flux:div. [Cancellation](QINilpotent/PaperII/Jumps/Cancellation.lean) allows both signs of the level and simultaneous crossings. REPAIRS.md records the shorter proof through inverse lines.

* [PlaneCR.CR.representation](QINilpotent/PaperII/PlaneCR/Representative.lean) produces holomorphic representatives on almost every translated disc directly from the weak equations. [PlaneCR.stationary](QINilpotent/PaperII/PlaneCR/Stationary.lean) recovers vanishing weak derivatives from constancy on the discs. [PowerSum.constant](QINilpotent/PaperII/PowerSum/Identity.lean) recovers the mass of one branch by polynomial interpolation at zero. [PowerSum.slice](QINilpotent/PaperII/PowerSum/Slice.lean) applies this to the actual signed counts, and [PowerSum.of_span](QINilpotent/PaperII/PowerSum/Horizontal.lean) passes from horizontal derivatives to admissibility. [Projection.choose](QINilpotent/PaperII/Projection/Generic.lean) constructs the required functional by real polarisation and avoidance of countably many proper subspaces. This completes §9.

* In §10 [HighestSpace.neutral](QINilpotent/PaperII/Highest/Neutral.lean) deduces spanning by neutral rotations directly from the compressed action. [HighestSpace.commuting](QINilpotent/PaperII/Highest/Euler.lean) uses the fixed class test on the highest leaf. [HighestSpace.at_most_two](QINilpotent/PaperII/Highest/Transport.lean) transports an independent commuting pair and applies flux:separate to the actual row map, ruling out highest dimension at least three.

* [Hankel.Expansion.factor](QINilpotent/PaperII/Hankel/Rank.lean) proves the finite factorisation and rank bounds, including the empty fibre. [Hankel.orientation](QINilpotent/PaperII/Hankel/Orientation.lean) combines the holomorphic argument with signed area on a plane. [Plane.separating](QINilpotent/PaperII/Plane/Functionals.lean) uses one countable dense family of projections for all finite fibres. [Plane.Oriented.weak](QINilpotent/PaperII/Plane/Conclusion.lean) uses the same exterior derivative as mult:leaf.

* [Primitive.curl](QINilpotent/PaperII/Primitive/Curl.lean) reduces the closedness of `p dq` to cofactor divergence when the two complex differentials are proportional. [Primitive.normalise](QINilpotent/PaperII/Primitive/Smooth.lean) integrates the smoothed forms and [Primitive.primitive](QINilpotent/PaperII/Primitive/Conclusion.lean) passes to a locally Lipschitz limit by a quadratic remainder estimate.

* [Phase.Good.term](QINilpotent/PaperII/Phase/Induction.lean) gives the integration by parts formula for products. [Phase.detect](QINilpotent/PaperII/Phase/Coordinates.lean) applies it by induction on homogeneous degree. Adjoining the resulting [coordinates](QINilpotent/PaperII/Phase/Lift.lean) gives the required injectivity. [Phase.fixed](QINilpotent/PaperII/Phase/Fixed.lean) proves constancy of the sign on each bilipschitz plane, using mult:plane and mult:leaf. See REPAIRS.md for the shorter construction.

* [EntirePlane.liouville](QINilpotent/PaperII/Entire/Liouville.lean) applies Liouville to bounded increments of smooth averages. [EntirePlane.Rotates.straight](QINilpotent/PaperII/Entire/Line.lean) extends linearity on almost every line to every base point by continuity. Comparing by dilations as in §8 and using horizontal generation then gives graded affinity.

* [Quarter.extend](QINilpotent/PaperII/Quarter/Extension.lean) extends a quarter turn from the highest plane. [Quarter.dichotomy](QINilpotent/PaperII/Quarter/Sign.lean) uses the Gram operator to test a conjugate on the plane itself. This avoids classifying the whole commutant. Applying mult:complex to the orbit of a nonzero highest vector rules out dimension two and completes §10.

* In §11 [FormSpan.Tests.complete](QINilpotent/PaperII/FormSpan/Orbit.lean) proves the span assertion by pairing alternating forms on tuples from an orthonormal basis. [WeakMinor.convergence](QINilpotent/PaperII/WeakMinor/Forms.lean) proves weak convergence on smooth tests by changing one row at a time. [WeakMinor.rank](QINilpotent/PaperII/WeakMinor/Rank.lean) uses the approximating inverse coordinates from mult:leaf to ensure that at least one top minor is nonzero on a set of positive measure.

* [Horizon.conclusion](QINilpotent/PaperII/Horizon/Conclusion.lean) builds a common first projection at infinity for every translate. The conclusion records a nonzero top minor and the transfer of vanishing identities in every degree. [Horizon.at_block](QINilpotent/PaperII/Horizon/Tangent.lean) passes identities from dense translates to an attained block by taking a tangent.
* [OrbitForms.selection](QINilpotent/PaperII/OrbitForms/Selection.lean) detects the orbit on one leaf by an open condition on its smaller frame. [OrbitForms.global](QINilpotent/PaperII/OrbitForms/Global.lean) compares it with the common projection. The argument works with countably many representatives and uses no choice of measurable representatives in the group.

* [LocalWeights.conclusion](QINilpotent/PaperII/LocalWeights/Conclusion.lean) extracts countably many labels by testing shrinking compact sets and differentiating the signed densities. [GraphLabel.Valid.countable](QINilpotent/PaperII/GraphLabel/Conclusion.lean) supplies the closed forms by projecting away from a basis direction and its possible graph values.
* [GenericFrame.Family.constant](QINilpotent/PaperII/GenericFrame/Conclusion.lean) applies Fubini to pairs of frames, detects a class of positive measure and makes its indicator constant. [GraphLimit.mult_linear](QINilpotent/PaperII/GraphLimit/Conditions.lean) carries the resulting graph identities to all attained blocks.
* [GraphLimit.no_rank](QINilpotent/PaperII/GraphLimit/Rank.lean) uses the inverse translate of the original plane. [LinearLaw.impossible](QINilpotent/PaperII/LinearLaw/Rigidity.lean) deduces constant increments and rules out movement of a point by the normalised map.

* [FaceOrbit.bound](QINilpotent/PaperII/FaceOrbit/Bound.lean) factors the projected lowering chart through the intersection of two faces. A linear section of the projected image [extends the bound](QINilpotent/PaperII/FaceOrbit/Generic.lean) by analyticity. [FaceOrbit.separated](QINilpotent/PaperII/FaceOrbit/Cover.lean) uses the dimension hypothesis only at the given face.
* [FirstRow.charts](QINilpotent/PaperII/FirstRow/Graph.lean) reads off a row of minimal height. [FirstRow.failure](QINilpotent/PaperII/FirstRow/Failure.lean) takes the span of good vectors under internal flows and extracts a highest root vector in the obstruction space. It uses mult:multiple and mult:projection.
* [Wall.Witness.strict](QINilpotent/PaperII/Wall/Sign.lean) proves positivity, even for an inactive root. [Wall.Reached.eq](QINilpotent/PaperII/Wall/Identity.lean) gives the equality of weight spaces. Both contradictions follow from [a single pairing calculation](QINilpotent/PaperII/Wall/Pairing.lean). [Wall.drop](QINilpotent/PaperII/Wall/Gap.lean) proves the automatic rank gap.

* For mult:proper, [Envelope.Free.vanish](QINilpotent/PaperII/Envelope/Fixed.lean) extends a bracket identity from a neighbourhood to the component of a stabiliser element with no non-zero fixed vector on the generated Lie algebra. [Envelope.word_rules](QINilpotent/PaperII/Envelope/Bracket.lean) and [Envelope.Rules.product](QINilpotent/PaperII/Envelope/Words.lean) give vanishing for products of eligible infinitesimal operators. [Envelope.rank_one](QINilpotent/PaperII/Envelope/Contraction.lean) identifies the contraction of a rank-one operator.

* [WallLine.Data.rank_one](QINilpotent/PaperII/WallLine/RankOne.lean) and [Data.endpoints](QINilpotent/PaperII/WallLine/Endpoints.lean) reduce commutation to a single bracket. [Data.directed](QINilpotent/PaperII/WallLine/Maximum.lean) and [Data.adjust](QINilpotent/PaperII/WallLine/Adjust.lean) choose the representative by two compact maximisations. [Thin.axis](QINilpotent/PaperII/WallLine/Axis.lean) and [Thin.involution](QINilpotent/PaperII/WallLine/Involution.lean) handle reversal. The [fixed-vector conclusion](QINilpotent/PaperII/WallLine/Fixed.lean) concerns the full compact stabiliser, so [leaf_euler_of_fixed](QINilpotent/PaperII/Face/Euler.lean) and [class_test](QINilpotent/PaperII/Face/Criterion.lean) apply. The real argument is recorded in [REPAIRS.md](REPAIRS.md).
* [Propagation.route](QINilpotent/PaperII/Propagation/Connection.lean) removes chords. [Selection](QINilpotent/PaperII/Propagation/Selection.lean) proves properness of the other walls and selects the last active node. [Propagation.obstruction](QINilpotent/PaperII/Propagation/Conclusion.lean) applies common:path to that suffix, then compares its mark with the full-support bound from mult:wall.

* In §12 [DoubleWall.Pair.square](QINilpotent/PaperII/DoubleWall/Clifford.lean) and [Pair.anticommutator](QINilpotent/PaperII/DoubleWall/Relations.lean) prove the Clifford relations on the two negative root spaces. [Pair.rotation_action](QINilpotent/PaperII/DoubleWall/Rotation.lean) is the basis-free form of mult:D. [Pair.rotate_long](QINilpotent/PaperII/DoubleWall/Normaliser.lean) gives the corresponding action on long parameters.
* [Pair.product](QINilpotent/PaperII/DoubleWall/Product.lean) gives a pointwise product of two orthogonal Clifford generators. [Pair.transport](QINilpotent/PaperII/DoubleWall/Transport.lean) transports the same product to the complement of the Clifford line. [Triple.no_outside](QINilpotent/PaperII/DoubleWall/Fourth.lean) shows that a fourth unit forces this complement to vanish. [Triple.eight](QINilpotent/PaperII/DoubleWall/Trace.lean) uses one triple product and [Pair.divides](QINilpotent/PaperII/DoubleWall/Divisibility.lean) splits off successive lines. Consequently [Pair.multiplicities](QINilpotent/PaperII/DoubleWall/Multiplicities.lean) proves both dimension columns of mult:rotation. The infinitesimal assertions are treated below.
* With an active short root and a highest line, [Pair.mark_ge_four](QINilpotent/PaperII/DoubleWall/Mark.lean) excludes mark two using the second-loss obstruction in mult:wall. [ActivePair.sum_ne_zero](QINilpotent/PaperII/DoubleWall/Squares.lean) proves non-vanishing for every non-empty finite family of unit directions, in preparation for mult:simple.

* [Triple.hamilton](QINilpotent/PaperII/DoubleWall/Hamilton.lean) proves that a single choice of third generator works on the whole short space when the long dimension is three. For long dimension seven [Pair.scalar_commutant](QINilpotent/PaperII/DoubleWall/Commutant.lean) gives the full real commutant. The [skew and orthogonal centralisers](QINilpotent/PaperII/DoubleWall/Centraliser.lean) are therefore zero and the two signs, respectively. Both arguments are recorded in [REPAIRS.md](REPAIRS.md).

* [Pair.mult_D](QINilpotent/PaperII/Rotations/Comparison.lean) checks the factor and sign on elementary rotations. [Frame.planes](QINilpotent/PaperII/Rotations/Frame.lean) shows these span the skew operators. The [operator and self-adjointness](QINilpotent/PaperII/Rotations/Operator.lean), [eigenvalue on the generators](QINilpotent/PaperII/Rotations/Eigen.lean) and [normaliser formula](QINilpotent/PaperII/Rotations/Calculation.lean) give [all three rows of the table](QINilpotent/PaperII/Rotations/Table.lean). The special unitary summand is expressed as skew maps commuting with the complex structure and trace-orthogonal to it. The symplectic summand consists of skew maps commuting with the quaternionic generators.
* [Pair.mem_image, Pair.ordered and Pair.soSeven_bracket](QINilpotent/PaperII/Rotations/Identification.lean) characterise the image intrinsically and verify the identification with the long skew algebra in the exceptional case. [Pair.neutral_image and Pair.realise](QINilpotent/PaperII/Rotations/Conclusion.lean) realise the full skew normaliser by neutral infinitesimal operators.

* [NeutralGroup/Fit](QINilpotent/PaperII/NeutralGroup/Fit.lean) maximises the sum of column pairings over a compact family of connected neutral rotations. [Frame.Critical.reflection](QINilpotent/PaperII/NeutralGroup/Reflection.lean) leaves at most a reflection in the long space. [Pair.no_reverse](QINilpotent/PaperII/NeutralGroup/NoReverse.lean) and [Pair.cancel_long](QINilpotent/PaperII/NeutralGroup/NoReflection.lean) exclude it in dimensions three and seven using the triple products.
* In the centraliser the [averaged plane](QINilpotent/PaperII/NeutralGroup/Average.lean) rules out a non-zero negative eigenspace at the maximum in dimensions one and three. [Pair.unitary](QINilpotent/PaperII/NeutralGroup/Unitary.lean) realises both centralisers this way. In dimension seven [Pair.minus](QINilpotent/PaperII/NeutralGroup/Sign.lean) realises the negative sign by a half-turn. The resulting [realisation theorem](QINilpotent/PaperII/NeutralGroup/Realisation.lean) applies to any orthogonal Clifford symmetry with trivial long sign in dimension one.
* [Real forms](QINilpotent/PaperII/NeutralGroup/RealForm.lean) and [reflection](QINilpotent/PaperII/NeutralGroup/Conjugation.lean) compute the antiunitary determinant. [Pair.orientation and Pair.short_lift](QINilpotent/PaperII/NeutralGroup/Orientation.lean) prove the character formula and the exact criterion for realisation on the short space. The [connected neutral group](QINilpotent/PaperII/NeutralGroup/Group.lean) is the identity component of the pointwise torus centraliser in the compact subgroup.

* Paper II §12, mult:neutral, the homology calculation. [Construction](QINilpotent/PaperII/Neutral/Construction.lean) chooses a homogeneous eigenbasis in increasing Carnot degree for the positive part of a diagonalisable graded subalgebra. Here logarithmic weights refer to the time-one automorphism. [Maximum](QINilpotent/PaperII/Neutral/Maximum.lean) computes the largest weight on chains, [Intertwine](QINilpotent/PaperII/Neutral/Intertwine.lean) computes the shifted differential with its sign and [Boundaries](QINilpotent/PaperII/Neutral/Boundaries.lean) reflects boundaries. [Resolution.homology](QINilpotent/PaperII/Neutral/Homology.lean) is the isomorphism of quotient spaces after choosing a generator of the positive determinant line. [Resolution.equivariant](QINilpotent/PaperII/Neutral/Determinant.lean) gives its transformation under commuting Lie endomorphisms.

* [Resolution.range_max](QINilpotent/PaperII/Neutral/Eigenspace.lean) and includeMax_injective identify the maximal quotient with the eigenspace on all homology. [Wall words](QINilpotent/PaperII/WallSpectrum/Weights.lean) have eigenvalues exp(nθ − k) in degree n and loss k. [Retraction](QINilpotent/PaperII/WallSpectrum/Retraction.lean) proves survival in ambient homology. [Component](QINilpotent/PaperII/WallSpectrum/Component.lean) passes equations modulo boundaries to the orthogonal class model. [Recover](QINilpotent/PaperII/WallSpectrum/Recover.lean) and [Raising](QINilpotent/PaperII/WallSpectrum/Raising.lean) recover the full torus weight and kill the positive roots. The class criterion takes a cycle of positive exterior degree and requires invariance, homogeneity and the maximal eigenvalue only modulo boundaries.

* For mult:simple the [positive frame](QINilpotent/PaperII/WallVolume/Volume.lean) consists of genuine wall words with integral losses. Its [total loss is positive](QINilpotent/PaperII/WallVolume/Loss.lean) for a cut above one. [based_fixed](QINilpotent/PaperII/WallVolume/Sign.lean) removes the top sign in even Carnot weight. [Proportional.word](QINilpotent/PaperII/WallVolume/Factor.lean) computes the effect on any wall word of rescaling the action on the short root space.
* [dichotomy and Volume.suffices_class](QINilpotent/PaperII/WallVolume/Dichotomy.lean) reduce the non-reduced case to finding an actual neutral cycle of the correct parity transforming either trivially or by the long-line character. [orient_connected](QINilpotent/PaperII/WallVolume/Connected.lean) and [Based.trivial](QINilpotent/PaperII/WallVolume/Long.lean) prove the factorisation of the determinant through the possible long sign.

* At the first cut [unit_test](QINilpotent/PaperII/WallClass/Unit.lean) treats even weight and trivial determinant. [horizontal_live](QINilpotent/PaperII/WallClass/Horizontal.lean) tests a horizontal cycle against closed covectors. [square_vector](QINilpotent/PaperII/WallClass/Square.lean) proves invariance and non-vanishing of the sum of squares. [first_cut](QINilpotent/PaperII/WallClass/FirstCut.lean) proves the positive test or reduces to even weight with a one-dimensional long space.

* [Last.split, Last.neutral and Last.abelian](QINilpotent/PaperII/LastCut/Split.lean) identify the two summands and check abelianness, including the integral loss calculation. [turn_exists](QINilpotent/PaperII/LastCut/Turn.lean) realises a quarter-turn on the short space. On the last neutral space this gives a [complex structure with the requisite conjugacy sign](QINilpotent/PaperII/LastCut/Complex.lean). [Last.even_after](QINilpotent/PaperII/LastCut/Parity.lean) and [Last.strict](QINilpotent/PaperII/LastCut/Height.lean) prove that the new weight is even and the new cut still exceeds one.

* [model_exists](QINilpotent/PaperII/LastLowering/Model.lean) realises the action on the whole Carnot algebra on the orthogonal complement of the relations. [Model.bracket](QINilpotent/PaperII/LastLowering/Derivative.lean) checks its infinitesimal action on the generating brackets. The [norm identity](QINilpotent/PaperII/LastLowering/Norm.lean) and [loss calculation](QINilpotent/PaperII/LastLowering/Descent.lean) give [neutral_nonzero](QINilpotent/PaperII/LastLowering/Nonzero.lean).
* The [neutral bivector](QINilpotent/PaperII/LastClass/Bivector.lean) has the long sign. [nonzero](QINilpotent/PaperII/LastClass/Detection.lean) pairs it with an area form, and [abelian_boundary](QINilpotent/PaperII/LastClass/Support.lean) excludes a boundary. [LastClass.active_pair](QINilpotent/PaperII/LastClass/Test.lean) proves the positive test for every active non-reduced node when the highest space is a line.

* [active_reduced](QINilpotent/PaperII/SimpleRoots/Reduced.lean), [unique_node](QINilpotent/PaperII/SimpleRoots/Single.lean) and [alternative](QINilpotent/PaperII/SimpleRoots/Alternative.lean) show that a multiple simple node forces a single reduced positive root. [skew_zero and self_central](QINilpotent/PaperII/SimpleRoots/Centraliser.lean) handle the case of simple root lines.
* [semisimple](QINilpotent/PaperII/DerivedSplit/Semisimple.lean) uses the trace form on the real derived algebra and rules out abelian ideals by Hilbert–Schmidt projection. [cartan](QINilpotent/PaperII/DerivedSplit/Cartan.lean) proves the Mathlib Cartan property. [diagonal](QINilpotent/PaperII/DerivedSplit/Diagonal.lean) gives actual real eigenspaces and [same_weight](QINilpotent/PaperII/DerivedSplit/Weights.lean) preserves every occurring horizontal weight space on restriction. [from_reduction](QINilpotent/PaperII/DerivedSplit/Conclusion.lean) puts these together and chooses the chamber and highest line from the standing reduction alone.

### §13, positive Serre algebra

* [Presentation](QINilpotent/PaperII/Serre/Presentation.lean) takes the quotient of the free Lie algebra on the positive generators by the ideal of the Serre relations. [Universal](QINilpotent/PaperII/Serre/Universal.lean) proves its universal property and induction on elements. The base field is a parameter.
* [Jet](QINilpotent/PaperII/Serre/Jet.lean) encodes a first-order variation with a formal scalar multiple of a derivation. This gives the [grading operators](QINilpotent/PaperII/Serre/Diagonal.lean), the [repeated commutator calculation](QINilpotent/PaperII/Serre/Repeated.lean) and [the lowering maps on the quotient](QINilpotent/PaperII/Serre/Lowering.lean). The scalar component retains the exceptional value on a simple generator.

* [Direct](QINilpotent/PaperII/SerreGrading/Direct.lean) proves that the multidegrees form a direct sum over every field of characteristic zero. [Height](QINilpotent/PaperII/SerreGrading/Height.lean) bounds the finite set of words up to each height. [Shift](QINilpotent/PaperII/SerreGrading/Shift.lean) and [Nilpotence](QINilpotent/PaperII/SerreGrading/Nilpotence.lean) prove the two shift rules and local nilpotence.
* [Ladder.zero_of_power](QINilpotent/PaperII/SerreStrings/Injective.lean) gives injections in both directions between opposite positions of each string. [Through](QINilpotent/PaperII/SerreStrings/Through.lean) applies this away from a single ray. [Orbit](QINilpotent/PaperII/SerreStrings/Orbit.lean) treats the exceptional ray by adjoining negatives.
* [Realisation.criterion, multiplicity and bound](QINilpotent/PaperII/SerreRoots/Criterion.lean) give the first part of split:root. [Discrete](QINilpotent/PaperII/SerreRoots/Discrete.lean) bounds the integer counts by inverting the degree and weight map on its image. [Realisation.finite_layer](QINilpotent/PaperII/SerreRoots/Block.lean) proves finite dimension at every fixed ordinary degree.

* [Chevalley.triangular](QINilpotent/PaperII/Chevalley/Triangular.lean) and [Chevalley.faithful](QINilpotent/PaperII/Chevalley/Faithful.lean) prove the required finite presentation using only the simple commutators and positivity of the finite Cartan datum. [Chevalley.finite_extension](QINilpotent/PaperII/Chevalley/Extension.lean) projects a graph of pairs of generators. [Chevalley.local_extension](QINilpotent/PaperII/Chevalley/Local.lean) passes to a sum of stable finite-dimensional subspaces.
* [Realisation.positive_base](QINilpotent/PaperII/SerreIdeal/FiniteType.lean) verifies positivity after deleting the distinguished node. [Generation](QINilpotent/PaperII/SerreIdeal/Generation.lean) identifies the positive ideal by induction from the extra letter. [Realisation.action](QINilpotent/PaperII/SerreIdeal/System.lean) and [derivations](QINilpotent/PaperII/SerreIdeal/Derivations.lean) construct its action. The signs use the negative simple roots, so the Cartan generators act by the negatives of the usual coroots.
* [SimpleSystem](QINilpotent/PaperII/SimpleSystem/Basis.lean) records a simple-root decomposition by simultaneous eigenspaces, zero space and the sign condition. [Independence](QINilpotent/PaperII/SimpleSystem/Independence.lean), [Generation](QINilpotent/PaperII/SimpleSystem/Generation.lean) and [Serre](QINilpotent/PaperII/SimpleSystem/Serre.lean) prove independence of the coroots, generation of the given algebra and the old Serre relations. [Highest](QINilpotent/PaperII/SimpleSystem/Highest.lean) checks the string bound on every finite-dimensional stable space.

* [Chevalley.simple_string](QINilpotent/PaperII/SerreHighest/String.lean) derives the string bound from irreducibility, even without a dimension assumption on degree one. [Primitive](QINilpotent/PaperII/SerreHighest/Primitive.lean) excludes a second highest vector by independence of the joint weights on its lowering words.
* [Highest](QINilpotent/PaperII/SerreQuotient/Highest.lean) records the generating module, its highest vector and the additional row. [Map](QINilpotent/PaperII/SerreQuotient/Map.lean) checks every relation in the semidirect sum. The [raising identity](QINilpotent/PaperII/SerreQuotient/Raising.lean) on the full algebra includes the exceptional coroot term. [Equivariance](QINilpotent/PaperII/SerreQuotient/Equivariance.lean) and [surjectivity](QINilpotent/PaperII/SerreQuotient/Surjection.lean) finish [split_root](QINilpotent/PaperII/SerreQuotient/Conclusion.lean). [Realisation.ofWeights](QINilpotent/PaperII/SerreQuotient/Lengths.lean) checks the metric formula for the enlarged datum. The input consists of the simple-root system with its decomposition and the integral Cartan data of the statement. No presentation or classification theorem is assumed.

### §13, orthogonal models

* [Evaluation](QINilpotent/PaperII/SerreEvaluation/Map.lean) starts with simple pairs at all nodes in the finite matrix algebra. [Descent](QINilpotent/PaperII/SerreEvaluation/Descent.lean) gives injectivity on every positive-norm component by transporting a putative kernel vector to a simple degree. [Separation](QINilpotent/PaperII/SerreEvaluation/Separation.lean) separates images of different multidegrees on a fixed layer. [Central](QINilpotent/PaperII/SerreEvaluation/Central.lean) proves that the kernel there is central and killed by every lowering.
* [Layer induction](QINilpotent/PaperII/SerreLayers/Principle.lean) remembers the ordinary degrees of both inputs to a bracket. [TraceTest.identity](QINilpotent/PaperII/LayerCocycle/Identity.lean) gives the scalar cocycle recurrence by Jacobi and invariance. [TraceTest.vanish](QINilpotent/PaperII/LayerCocycle/Vanish.lean) uses skewness and the non-zero total degree to conclude.

* [Pair](QINilpotent/PaperII/PeriodicModel/Pair.lean) isolates the alternating matrix spaces. [Crossing](QINilpotent/PaperII/PeriodicModel/Crossing.lean) and [Extend](QINilpotent/PaperII/PeriodicModel/Extend.lean) construct the invariant extension of a mixed pairing directly from the trace, treating the possible common constituent without a case split. [Surjective](QINilpotent/PaperII/PeriodicImage/Surjective.lean) proves layerwise surjectivity from the matrix data. [Fixed.vanish and Model.injective](QINilpotent/PaperII/PeriodicTest/Vanish.lean) reduce injectivity to separation of fixed vectors by invariant functionals.

* [TraceCasimir](QINilpotent/PaperII/TraceCasimir/Trace.lean) proves non-degeneracy of the trace form on the image using the integral coroot weights. [The Casimir](QINilpotent/PaperII/TraceCasimir/Operator.lean) commutes with the image and has non-zero trace when the image is non-zero. [Chevalley.separate](QINilpotent/PaperII/TraceCasimir/Separate.lean) uses the Fitting projection and induction on dimension for the required separation. [PeriodicModel.separates](QINilpotent/PaperII/PeriodicSeparation/Separation.lean) applies this proof to the kernel. [PeriodicModel.alternating and Identification.bracket](QINilpotent/PaperII/PeriodicSeparation/Alternation.lean) give the full matrix description from the two parts, the simple matrices at all nodes and the Euclidean data.

* [ExtraPair](QINilpotent/PaperII/ExtraPair/Criterion.lean) constructs the missing simple pair from the even system and its highest vector in the odd space. The only extra tests at marked nodes are the last non-zero and the first zero brackets. The resulting identification evaluates each ordinary generator at its prescribed lowering and the new generator at the prescribed vector.

* [OrthogonalUnits](QINilpotent/PaperII/OrthogonalUnits/Brackets.lean) treats an arbitrary diagonal form with signs. [SymmetricModel](QINilpotent/PaperII/SymmetricModel/Simple.lean) proves irreducibility by projecting to a coordinate plane, then using a third index. [VectorModel](QINilpotent/PaperII/VectorModel/Pair.lean) gives the off-diagonal blocks. [symmetric_layers](QINilpotent/PaperII/SymmetricModel/Layers.lean) and [vector_layers](QINilpotent/PaperII/VectorModel/Layers.lean) prove the two layer identifications for a simple system generating the skew matrices, its highest line in the natural representation and independent Euclidean data, including the exact marked strings.

* [FirstCoordinate](QINilpotent/PaperII/OrthogonalLayers/FirstCoordinate.lean) and [Length](QINilpotent/PaperII/OrthogonalLayers/Length.lean) check the marking and the new length from the root coordinates. [System](QINilpotent/PaperII/OrthogonalLayers/System.lean) derives generation from the simple system. [Conclusion](QINilpotent/PaperII/OrthogonalLayers/Conclusion.lean) proves both cases of split:layers. The simple system and its highest vector are input data here. Constructing them for the real applications and proving descent for the truncated quotient are separate tasks.

* [OrthogonalAdjoint](QINilpotent/PaperII/OrthogonalAdjoint/Simple.lean) proves irreducibility over the reals in Lorentz signature including dimension four. [RealLayers](QINilpotent/PaperII/RealLayers/Equivalence.lean) identifies each surviving real layer with its matrix model by simultaneously evaluating the same Lie words. [QuotientModel](QINilpotent/PaperII/QuotientModel/Descent.lean) proves that the real relations descend from the complex ones when the two evaluations agree on generators, given their real embeddings and the indicated lowering actions on the complex target. [Symmetry](QINilpotent/PaperII/QuotientModel/Symmetry.lean) transports derivations and compact symmetries including the scalar to the ordinary degree.

* [RealExtension](QINilpotent/PaperII/RealExtension/Criterion.lean) complexifies the real Lie algebra and the infinitesimal action, and transfers the real tangent relation to the marked complex relations. [MatrixRealForm.compare_vector and compare_symmetric](QINilpotent/PaperII/MatrixRealForm/Descent.lean) instantiate both real forms with entrywise projection.

* [WittPlane](QINilpotent/PaperII/WittPlane/Generate.lean), [WittSystem](QINilpotent/PaperII/WittSystem/Step.lean) and [WittCoordinates](QINilpotent/PaperII/WittCoordinates/Line.lean) add a hyperbolic plane, preserving generation and producing the simple matrices and coordinates for the new highest line. [WittBase](QINilpotent/PaperII/WittBase/Four.lean) gives the low-dimensional start. [Witt.full_system](QINilpotent/PaperII/WittFrame/Lorentz.lean) carries out the induction with the specified real null line in every Lorentz signature of dimension at least three. [Witt.vector and Witt.symmetric](QINilpotent/PaperII/WittFrame/Comparison.lean) now require only real data, generation, the action by derivations and the indicated tangent relation.

### §14, one reduced root

* [Koszul operators](QINilpotent/PaperII/Koszul/Operators.lean) use alternating maps with values in the homology space. The [rotation](QINilpotent/PaperII/Koszul/Rotation.lean) and [Laplacian](QINilpotent/PaperII/Koszul/Identity.lean) are computed pointwise. [Positivity](QINilpotent/PaperII/Koszul/Positivity.lean), [exactness](QINilpotent/PaperII/Koszul/Exact.lean) and [cancellation](QINilpotent/PaperII/Koszul/Cancellation.lean) need no Hodge theorem.
* [RankOne.Data](QINilpotent/PaperII/RankOne/Data.lean) supplies Euclidean parameters in each multiplicity. [Conjugation](QINilpotent/PaperII/RankOne/Conjugation.lean) and [Infinitesimal](QINilpotent/PaperII/RankOne/Infinitesimal.lean) derive the mixed commutator on the invariant space. [Stability](QINilpotent/PaperII/RankOne/Stable.lean) and [Test](QINilpotent/PaperII/RankOne/Test.lean) turn the Koszul calculation on the actual homogeneous homology into the positive test of §6.
* [RankChains](QINilpotent/PaperII/RankChains/Cartan.lean) uses ordinary degree and the eigenvalue on the coroot. [Primitive](QINilpotent/PaperII/RankChains/Primitive.lean) proves that CE boundaries have equivariantly chosen primitives. [Transport](QINilpotent/PaperII/RankChains/Transport.lean) and [Dimensions](QINilpotent/PaperII/RankChains/Dimensions.lean) commute the two gradings and the fixed space with passage to homology. [Data.euler](QINilpotent/PaperII/RankChains/Euler.lean) proves the first assertion of split:euler in signed exterior dimensions, using the full chamber group.

* [Deletion](QINilpotent/PaperII/RankFixed/Deletion.lean) and [Dual](QINilpotent/PaperII/RankFixed/Dual.lean) give the contraction homotopy for insertion of a fixed vector. [Difference](QINilpotent/PaperII/RankFixed/Difference.lean) identifies the Euler coefficient as the difference of two adjacent coefficients for the complement. [Positive](QINilpotent/PaperII/RankFixed/Positive.lean) iterates this relation along a single ray. [Top](QINilpotent/PaperII/RankFixed/Top.lean) identifies the sign and proves faithful action of the normalised group on the Euclidean parameters. [Signs](QINilpotent/PaperII/RankFixed/Signs.lean) and [Euler](QINilpotent/PaperII/RankFixed/Euler.lean) complete both assertions.

* [RankString](QINilpotent/PaperII/RankString/Column.lean) defines the successive bracket columns. The [raising](QINilpotent/PaperII/RankString/Raising.lean) and [loss](QINilpotent/PaperII/RankString/Four.lean) calculations give invariance and rule out four-chain boundaries. [ThreeChain](QINilpotent/PaperII/ThreeChain/Live.lean) detects the chain by a sum of squares. [Boundary](QINilpotent/PaperII/ThreeChain/Boundary.lean), [Jacobi](QINilpotent/PaperII/ThreeChain/Obstruction.lean) and [Test](QINilpotent/PaperII/ThreeChain/Test.lean) complete the two cases. [Last](QINilpotent/PaperII/ThreeChain/Last.lean) also gives the test starting at an earlier non-zero column.

* The common argument for split:q2 and split:quartic is in [HighestGraph](QINilpotent/PaperII/HighestGraph/Frame.lean). [Projection](QINilpotent/PaperII/HighestGraph/Weights.lean) isolates the highest line. [Invariance](QINilpotent/PaperII/HighestGraph/Invariance.lean) and [Equivalence](QINilpotent/PaperII/HighestGraph/Equivalence.lean) identify the two horizontal representations. [Action](QINilpotent/PaperII/HighestGraph/Action.lean) checks the actions including compact symmetries. [Strata](QINilpotent/PaperII/HighestGraph/Strata.lean), [Input](QINilpotent/PaperII/HighestGraph/Input.lean) and [Column](QINilpotent/PaperII/HighestGraph/Column.lean) supply the generating map, derivations and all marked relations from the vanishing column.

* [LightFrame](QINilpotent/PaperII/LightFrame/Comparison.lean) realises the two frames and applies the real comparison theorems. [OmittedLayer](QINilpotent/PaperII/OmittedLayer/Omission.lean) locates the actual last stratum and forms the missing bracket. Its [cocycle identity](QINilpotent/PaperII/OmittedLayer/Closed.lean) and [equivariance](QINilpotent/PaperII/OmittedLayer/Action.lean) hold in both models.
* [Pfaffian](QINilpotent/PaperII/Pfaffian/Closed.lean) checks closedness of the contracted exterior square, the [quartic](QINilpotent/PaperII/Pfaffian/Quartic.lean) and [vector](QINilpotent/PaperII/Pfaffian/Vector.lean) cycles, and the [dual highest-class test](QINilpotent/PaperII/Pfaffian/Test.lean). [OmittedPair](QINilpotent/PaperII/OmittedPair/Criterion.lean) uses the trace pairing with the opposite vectors. [LightTrace](QINilpotent/PaperII/LightTrace/Opposite.lean) and [LightChanges](QINilpotent/PaperII/LightChanges/Positive.lean) finish the matrix calculations, including the action of the entire compact chamber group.

* For split:one, [column_one_zero](QINilpotent/PaperII/SecondLevel/Column.lean) treats every nonzero first column with highest value greater than two. In the case of split:enlarged, [Raise](QINilpotent/PaperII/SecondLevel/Raise.lean) proves the second contraction formula. [Flat](QINilpotent/PaperII/Enlarged/Flat.lean), [Dimensions](QINilpotent/PaperII/Enlarged/Dimensions.lean) and [Proper](QINilpotent/PaperII/Enlarged/Proper.lean) supply the commuting plane, dimension and properness.
* [Graph](QINilpotent/PaperII/Enlarged/Graph.lean) and [Identify](QINilpotent/PaperII/Enlarged/Identify.lean) retain the tangent space and mixed second derivatives in perpendicular directions. The projected rank is exactly one less and the projected plane determines the parameter. [Local](QINilpotent/PaperII/PlaneOrbit/Local.lean) gives compact representatives and the local chart. [Global](QINilpotent/PaperII/PlaneOrbit/Global.lean) and [Generic](QINilpotent/PaperII/PlaneOrbit/Generic.lean) clear denominators and prove the generic chart property for every orbit plane.

* [Range](QINilpotent/PaperII/PlaneTest/Range.lean) proves Borel measurability of the range projection in every rank. [Exchange](QINilpotent/PaperII/PlaneTest/Exchange.lean), [Descent](QINilpotent/PaperII/PlaneTest/Descent.lean) and [Tests](QINilpotent/PaperII/PlaneTest/Tests.lean) apply the first leaf law to the retained projection with any Borel projection event. [Span](QINilpotent/PaperII/TraceAxes/Span.lean) recovers the kernel lines. [Split](QINilpotent/PaperII/PlaneAxes/Split.lean) and [Extend](QINilpotent/PaperII/PlaneLaw/Extend.lean) extend the weighted law to all constant forms by a countable measurable partition with a common error bound.
* [Chart.constant](QINilpotent/PaperII/PlaneLaw/Conclusion.lean) applies the second leaf law. [Compare](QINilpotent/PaperII/PlaneRigidity/Compare.lean), [Leaves](QINilpotent/PaperII/PlaneRigidity/Leaves.lean) and [Affine](QINilpotent/PaperII/PlaneRigidity/Affine.lean) use the common limit in degrees one and top, stabilise every orbit plane and apply the existing no-rank-one criterion. This proves global affinity without a minimal-counterexample assumption.

* [Binary](QINilpotent/PaperII/Binary/String.lean) and [Parity](QINilpotent/PaperII/Binary/Parity.lean) prove positivity and evenness of the mark in dimension greater than one by following the last vector along the connected punctured parameter space. [Basis](QINilpotent/PaperII/Binary/Basis.lean) and [Transform](QINilpotent/PaperII/Binary/Transform.lean) calculate all horizontal weight spaces when there is one lowering. [Entries](QINilpotent/PaperII/Binary/Entries.lean), [Band](QINilpotent/PaperII/Binary/Band.lean), [Interior](QINilpotent/PaperII/Binary/Interior.lean) and [Jacobi](QINilpotent/PaperII/Binary/Jacobi.lean) move the surviving brackets along their antidiagonals. [Detection](QINilpotent/PaperII/Binary/Detection.lean) uses the first kernel to exclude all binary marks at least three except four. [Linear](QINilpotent/PaperII/Binary/Linear.lean) and [Positive](QINilpotent/PaperII/Binary/Positive.lean) close the mark-one chain and combine the cases. [Conclusion](QINilpotent/PaperII/Binary/Conclusion.lean) proves split:one.

* [Higher/Reduction](QINilpotent/PaperII/Higher/Reduction.lean) combines mult:simple and split:one. It produces a [Frame](QINilpotent/PaperII/Higher/Frame.lean) of split rank at least two in a reduced counterexample. [Marks](QINilpotent/PaperII/Higher/Marks.lean) gives unit markings, commuting walls, the first bracket relations and motion of distinct markings.
* [Signs](QINilpotent/PaperII/Higher/Signs.lean) and [Letters](QINilpotent/PaperII/Higher/Letters.lean) prescribe an integral torus direction reading the simple signs and a grading shift reading the top sign. [Spectral](QINilpotent/PaperII/Higher/Spectral.lean), [Bracket](QINilpotent/PaperII/Higher/Bracket.lean), [Exterior](QINilpotent/PaperII/Higher/Exterior.lean) and [Leaf](QINilpotent/PaperII/Higher/Leaf.lean) extend the sign rule to chains. [Homology](QINilpotent/PaperII/Higher/Homology.lean) applies it on the entire indicated weight space. [Outside](QINilpotent/PaperII/Higher/Outside.lean), [Stabiliser](QINilpotent/PaperII/Higher/Stabiliser.lean), [Raise](QINilpotent/PaperII/Higher/Raise.lean) and [Obstruction](QINilpotent/PaperII/Higher/Obstruction.lean) apply the ray criterion. [FaceClass](QINilpotent/PaperII/Higher/FaceClass.lean) proves survival by the graded retraction. [Sign](QINilpotent/PaperII/Higher/Sign.lean) and [Degree](QINilpotent/PaperII/Higher/Degree.lean) use exponentiated actions. [Differential](QINilpotent/PaperII/Higher/Differential.lean) and [Infinitesimal](QINilpotent/PaperII/Higher/Infinitesimal.lean) take the derivatives in the manuscript directly.

* In §15, [MarkPair/Drop](QINilpotent/PaperII/MarkPair/Drop.lean) and [Force](QINilpotent/PaperII/MarkPair/Force.lean) use two weights missed on deletion to apply mult:wall. [Raise](QINilpotent/PaperII/MarkPair/Raise.lean), [Square](QINilpotent/PaperII/MarkPair/Square.lean), [Commutation](QINilpotent/PaperII/MarkPair/Commutation.lean) and [Adjacency](QINilpotent/PaperII/MarkPair/Adjacency.lean) rule out orthogonal markings directly. [Angles](QINilpotent/PaperII/MarkPair/Angles.lean) eliminates triangles. [Exchange](QINilpotent/PaperII/MarkPair/Exchange.lean) proves that a pair of markings is exchanged and its edge is simple. [Connected](QINilpotent/PaperII/MarkPair/Connected.lean) proves connectedness.

* [SerreForm](QINilpotent/PaperII/SerreForm/Comparison.lean), [IndexedFace](QINilpotent/PaperII/IndexedFace/Choice.lean), [SerreImage](QINilpotent/PaperII/SerreImage/Pieces.lean) and [FaceImage](QINilpotent/PaperII/FaceImage/Existence.lean) implement the enlarged presentation on an arbitrary marked face of §15. The old relations follow from commutator strings, the column from the horizontal strings and the row from the first horizontal relation. The image is **equal** to the corresponding stratum in every positive degree, and carries the stated torus weight. A sum of squares on the edges gives [the comparison criterion](QINilpotent/PaperII/FaceImage/Compare.lean), including the ratios forced by equality.

* [FaceBound](QINilpotent/PaperII/FaceBound/Consequences.lean) and [MarkedPath](QINilpotent/PaperII/MarkedPath/Forced.lean) prove the strict and weak comparison tests directly in the real diagram, and the path, fork and short-end exclusions in §15. The path sum is a root. Two successive full losses give the wall dimension estimate. Reflecting the larger loss in the path sum would give twice the terminal short simple root or the sum of the two perpendicular tips. This handles vector ends in B and D, including the middle of A₃, without representation tables.

* [DoublePath](QINilpotent/PaperII/DoublePath/Maximum.lean) finishes the diagram reduction up to the symplectic standard face. A maximal path of simple edges has a multiple bond at the end. Projecting away neighbours and testing two explicit positive combinations of roots bounds the possible extensions. `Frame.candidates` gives exactly the five marked diagrams of the table or a three-vertex symplectic standard face. No Dynkin list or external representation table is used.

* [SimpleSign](QINilpotent/PaperII/SimpleSign/SimpleCycle.lean), [SymplecticFace](QINilpotent/PaperII/SymplecticFace/Span.lean), [SymplecticCentre](QINilpotent/PaperII/SymplecticCentre/Layers.lean), [FaceVolume](QINilpotent/PaperII/FaceVolume/TwoStep.lean), [SymplecticWedge](QINilpotent/PaperII/SymplecticWedge/Volumes.lean) and [SymplecticAction](QINilpotent/PaperII/SymplecticAction/Five.lean) prove the remaining diagram exclusion and `Frame.five_diagrams`. Testing a single raising per simple line suffices. For the standard C₃ face the six weight vectors form a basis, equality in the comparison bounds the second layer by a line, and the third is zero. The square of the inverse bivector on the abelian face and its cube wedged with the central bracket in the other case give actual surviving classes. Both are excluded by split:sign. This proves the five possibilities for the marked graph. The layer identifications and uniqueness are treated below.

* [Real-root preimages](QINilpotent/PaperII/SerreImageLift/Backward.lean) allow a lowering step to be read backwards in the actual quotient when its target is real and the source has negative Cartan integer. [Identification](QINilpotent/PaperII/ActualWeights/Identify.lean) equates each multigraded image with the entire torus eigenspace in the corresponding stratum. [Simple operators](QINilpotent/PaperII/ActualWeights/Shift.lean), their [norm identities](QINilpotent/PaperII/ActualWeights/Sizes.lean) and [half-turns](QINilpotent/PaperII/ActualWeights/Mirror.lean) give [Support](QINilpotent/PaperII/ActualWeights/Support.lean), the closure rules for the set of actual weights, starting from the [highest vector](QINilpotent/PaperII/ActualWeights/Entrance.lean).

* [Integral lengths and coroot divisibility](QINilpotent/PaperII/TableCalculus/Divisibility.lean) prove the degree restrictions uniformly. The [four forms](QINilpotent/PaperII/TableCalculus/Forms.lean), [bounded boxes](QINilpotent/PaperII/TableCalculus/Box.lean), [rank-three bounds](QINilpotent/PaperII/TableCalculus/Triples.lean) and [half-sums](QINilpotent/PaperII/TableCalculus/HalfSums.lean) exhaust the possible weights. [Orbits](QINilpotent/PaperII/TableCalculus/Orbits.lean) use ascent to the unique maximum. [Second](QINilpotent/PaperII/TableCalculus/Second.lean) forces the long orbit from a short weight where required. [Layers](QINilpotent/PaperII/TableCalculus/Layers.lean) and [Spin](QINilpotent/PaperII/TableCalculus/Spin.lean) give the first-layer support and force all listed non-zero internal weights in layer two given any non-zero internal weight there. The zero internal weight and the bracket are treated below.

* [Palindromic paths](QINilpotent/PaperII/Opposite/Paths.lean) and [non-vanishing](QINilpotent/PaperII/Opposite/Steps.lean) give the lowest line directly. [Pairing](QINilpotent/PaperII/Opposite/Pairing.lean) and [Radical](QINilpotent/PaperII/Opposite/Radical.lean) exclude any singular vector of zero internal weight in degree two. Consequently [each non-zero bracket](QINilpotent/PaperII/Opposite/Second.lean) forces the complete table away from zero. The [primitive third layer](QINilpotent/PaperII/Opposite/Third.lean), if present, contains all short weights and has no trivial summand. Its opposite line in degree two is reached by raising from a negative long weight.

* [Gram comparison](QINilpotent/PaperII/ZeroGram/Comparison.lean) and [the simple angles](QINilpotent/PaperII/ZeroGram/Angles.lean) give an independent family in internal weight zero. The [basis proof](QINilpotent/PaperII/ZeroGram/Basis.lean) uses detection by simple raisings for spanning. [Planes](QINilpotent/PaperII/ZeroGram/Planes.lean) and [Triples](QINilpotent/PaperII/ZeroGram/Triples.lean) give the full weight multiplicities and dimensions in all five rows under the remaining non-zero bracket condition. The spin row stops at step two.

* [Two full-support losses](QINilpotent/PaperII/NonzeroFace/Force.lean) would force a root for an abelian face. Explicit reflections rule this out in [type A](QINilpotent/PaperII/NonzeroFace/Adjoint.lean) and [types B and C](QINilpotent/PaperII/NonzeroFace/Three.lean). The G₂ face is the entire diagram, hence has a non-zero bracket by the third tensor.

* [Coverage](QINilpotent/PaperII/FaceQuotient/Coverage.lean) for the universal presentation implies [the same kernel](QINilpotent/PaperII/FaceQuotient/Kernel.lean) in all realisations. In the zero internal multidegree one quotients by the part killed by all ordinary generators. No further relations occur. [Comparison](QINilpotent/PaperII/FaceQuotient/Compare.lean) identifies any two presented brackets, [Unique](QINilpotent/PaperII/FaceQuotient/Unique.lean) fixes the specified horizontal generators, and [Only](QINilpotent/PaperII/FaceQuotient/Only.lean) proves uniqueness of the resulting equivalence on the second layer. The [rank-two](QINilpotent/PaperII/FaceQuotient/Presented.lean) and [rank-three](QINilpotent/PaperII/FaceQuotient/Three.lean) applications use the original bracket with domain the horizontal face.

* [Complex irreducibility](QINilpotent/PaperII/Absolute/Complex.lean) is proved on real and imaginary parts with multiplication by the imaginary unit. [Finite height](QINilpotent/PaperII/Absolute/Finite.lean) follows from the positive multigrading. [Projection](QINilpotent/PaperII/Absolute/Projection.lean) preserves singularity. [Ascent](QINilpotent/PaperII/Absolute/Ascent.lean) and [the highest module test](QINilpotent/PaperII/Absolute/Module.lean) identify the highest weights of both layers via the simple operators and coroot labels.

* [FiveFaces](QINilpotent/PaperII/FiveFaces/Five.lean) assembles split:five. Given the hypothesised failure and its frame, the conclusion holds for any orthogonal model (available by `LastLowering.model_exists`). Each [row](QINilpotent/PaperII/FiveFaces/Row.lean) gives the two modules by their simple coroot labels, complex irreducibility and actual real dimensions. In order A₂, B₃, C₃, G₂ short, G₂ long the pairs of labels are (11,11), (001,100), (010,200), (10,10) and (01,01). These are highest-weight descriptions. No identification with a particular matrix or Clifford realisation is needed. The bracket presentation applies to the actual first and second subspaces. [Listing.unique_bracket](QINilpotent/PaperII/FaceQuotient/Only.lean) expresses the uniqueness conclusion.

* [FaceCut](QINilpotent/PaperII/FaceCut/Doubling.lean) realises the integral weight functional by a torus element times a dilation. The selected one-dimensional spaces give a basis of the whole positive subspace. Conjugation by a torus element doubles a simple raising parameter, so the determinant of the restricted flow equals its square. It is non-zero. [FaceWedge](QINilpotent/PaperII/FaceWedge/Obstruction.lean) applies the §12 boundary computation in its own ordered basis, with determinant independent of this choice. A neutral horizontal factor survives by the horizontal projection. Its change under a raising at a strictly dominant cut vanishes upon wedging with the positive volume.
* [FiniteSelection](QINilpotent/PaperII/FiniteSelection/Four.lean) checks the finite sums for A₂, B₃ and both C₃ cutoffs, with degrees 6, 10, 22 and 24. It proves the upper bounds excluding all further layers and checks the stabilisers, including the unequal losses for A₂. [TripleSelection](QINilpotent/PaperII/TripleSelection/Volumes.lean) sums the positive short and long G₂ weights by entire orbits. Parity is proved in every stratum and accumulated over the ambient step, with no assumption that a given orbit occurs in a higher layer. The resulting internal weight is still positive after adjusting the degree. This completes split:volumes.

### Conclusion of the first proof

[FirstProof.no_reduced](QINilpotent/PaperII/FirstProof/End.lean) takes the frame supplied by Higher.from_reduction and the orthogonal model supplied by LastLowering.model_exists. The five rows and the volume obstruction now apply to exactly the same data. The [minimal reduction](QINilpotent/PaperII/Reduction/Minimal.lean) changes only the horizontal frame, so this rules out every example of least horizontal dimension. [FirstProof.affinity](QINilpotent/PaperII/FirstProof/Global.lean) therefore has just the first-kernel condition in addition to the group data. The step parameter is an upper bound. Any non-zero horizontal space with zero first kernel has non-zero third layer. The trivial group is included as well. The separate theorem FirstProof.first_iff identifies the kernel with the centraliser of the full second stratum. The conclusion [globalAffinity](QINilpotent/PaperII/Minimal/Affinity.lean) quantifies over actual bilipschitz equivalences and produces a continuous automorphism with continuous inverse commuting with all positive dilations, followed by left translation by the image of the identity.

### Second proof, conjugating translations and using signed moments

* [The conjugation argument](QINilpotent/PaperII/ShortTranslation/Theorem.lean) gives a non-affine map with bounded displacement in its first two coordinates. [One translate](QINilpotent/PaperII/ShortSigned/Endleaf.lean) is enough to conclude on a projected leaf with trivial graph parameters. [Signed support](QINilpotent/PaperII/ShortSigned/Fibre.lean) supplies the same translate on every fibre.

* For [the highest line](QINilpotent/PaperII/ShortTop/Line.lean), an [interpolation on finitely many fibres](QINilpotent/PaperII/ShortAtoms/Difference.lean) and the [return of a level](QINilpotent/PaperII/ShortAtoms/Shifts.lean) replace the fixed support argument. [Recovery](QINilpotent/PaperII/ShortAtoms/Recovery.lean) sees the points whose first coordinates cancel in the unweighted count. The [directional level selection](QINilpotent/PaperII/ShortAtom/Track.lean) preserves a non-zero signed image and all the cofactor equations.

* [The proper faces](QINilpotent/PaperII/ShortWall/Theorem.lean), [markings](QINilpotent/PaperII/ShortMarks/Theorem.lean) and [propagation to the split case](QINilpotent/PaperII/ShortSplit/Theorem.lean) give the geometric hypotheses for the shared diagram argument. See the [alternative proofs for §§16–19](REPAIRS.md#paper-ii-leaves).

### Second proof, the split matrix images in §22

* [Comparison of highest lines](QINilpotent/PaperII/ImageWords/Compare.lean) pairs the lowering words in the two models. The kernel calculation uses the transpose relations and a positive form. The [derived algebra](QINilpotent/PaperII/ImageGeneration/Derived.lean) is generated by the simple operators and their transposes. [Testing a relation](QINilpotent/PaperII/ImageSource/First.lean) at loss one reduces to testing the corresponding simple letters.
* The [adjoint models](QINilpotent/PaperII/ImagePair/Adjoint.lean) rule out the adjoint marks of A₂ and G₂ under the quadratic descent criterion. The highest root is obtained by reflection. Its commutator with its transpose supplies a coroot in the horizontal image, contradicting nilpotence.
* The [short fundamental model of G₂](QINilpotent/PaperII/SevenTarget/Theorem.lean) uses integer matrices in a split basis. The [cross product](QINilpotent/PaperII/SevenModule/Cross.lean), the [absence of fixed vectors](QINilpotent/PaperII/SevenMatrix/Separate.lean), the [simple brackets](QINilpotent/PaperII/SevenMatrix/Columns.lean) and [the explicit non-nilpotence test](QINilpotent/PaperII/SevenMatrix/Cycle.lean) are checked. As for the two adjoint cases, the statement is conditional on the [descent criterion](QINilpotent/PaperII/SymbolLossStatement/Basic.lean) and the horizontal quadratic relations.

* [FourStrings](QINilpotent/PaperII/FourStrings/Exclude.lean) exhibits the inverse symplectic bivector on the four weight lines of a proper double bond. Its loss has height three. [ImageFaces](QINilpotent/PaperII/ImageFaces/Split.lean) uses this obstruction to exclude the two three-node rows. For two neighbouring marks, [three reflections](QINilpotent/PaperII/ImageFaces/Marks.lean) already suffice to test the bottom loss. The proof uses the shared diagram reduction through five_diagrams and the [descent theorem](QINilpotent/PaperII/SymbolLossDescent/Theorem.lean). [SecondProof.faces](QINilpotent/PaperII/SecondProof/End.lean) supplies the proper face conclusions.

### Second proof, the scope of the cohomology and rank-one results

* [The restriction and multiplication tests](QINilpotent/PaperII/SymbolTestRigidity/Theorem.lean) work with an arbitrary invariant complex coefficient space and a real generating highest line. [The relation theorem](QINilpotent/PaperII/SymbolLossRelation/Theorem.lean) and its strict higher-degree consequence use restricted weights on homology. These are sufficient for [quadratic and cubic descent](QINilpotent/PaperII/SymbolLossDescent/Theorem.lean). [The complex criterion](QINilpotent/PaperII/SymbolComplexOrder/Theorem.lean) uses the entire positive root order. [Weight occurrence](QINilpotent/PaperII/SymbolComplexOrder/Homology.lean) is characterised by evaluation on cycles. [The complex restriction step](QINilpotent/PaperII/SymbolComplexIdeal/Theorem.lean) forces the deficit to be a marked simple root. [The absolute Cartan comparison](QINilpotent/PaperII/SymbolComplexRelation/Root.lean) and [the ascent to a terminal degree](QINilpotent/PaperII/SymbolComplexRelation/Theorem.lean) include nonsplit data. Passage from homology to the quotient of the defining ideal is under review.
* [The Euler test](QINilpotent/PaperII/ShortFixed/Theorem.lean) and [the vanishing of the first quadratic brackets](QINilpotent/PaperII/ShortQuadratic/Theorem.lean) when the mark exceeds two cover both rank-one systems. [Short.first_descendants](QINilpotent/PaperII/ShortQuadratic/First.lean) also converts a test on simple operators into a test on all first descendants in arbitrary rank.

* [The cohomology formulation](QINilpotent/PaperII/SymbolCohomologyAudit/Theorem.lean) works in the actual cohomology of the algebra. [Inverse pullback](QINilpotent/PaperII/SymbolCohomologyInverse/Relations.lean) gives the negative transpose on the dual of generating relations. Reversing the chamber at the same time preserves the loss coordinates. The [two tests](QINilpotent/PaperII/SymbolCohomologyTotal/Theorem.lean) range over all Carnot weights.

### Second proof, completing the rank-one cases

* [The cubic tests](QINilpotent/PaperII/ShortCubic/Theorem.lean) give the reduced cases through mark four and exclude odd marks. In the non-reduced case the double root forces an even mark at least four. The [trace calculation](QINilpotent/PaperII/ShortAxis/Half.lean) and the [coupling at mark four](QINilpotent/PaperII/ShortCoupling/Theorem.lean) work in both systems. Thus [the remaining mark](QINilpotent/PaperII/ShortCoupling/Large.lean) must be even and at least six.
* The [contragredient comparison](QINilpotent/PaperII/Spherical/Reversal.lean) gives a symmetric involution for any even mark. The [moment calculation](QINilpotent/PaperII/LargeWeight/First.lean) yields the [simple relation](QINilpotent/PaperII/LargeMatrix/Simple.lean) on the sum of a line, the derived algebra and the horizontal module. A [commuting skew endomorphism](QINilpotent/PaperII/LargeFixed/Trace.lean) vanishes. The [commutator recurrence](QINilpotent/PaperII/LargeCycle/Positive.lean) preserves two strictly positive coefficients, contradicting [termination of the grading](QINilpotent/PaperII/LargeCycle/NoLift.lean).
* [SecondProof.no_counterexample](QINilpotent/PaperII/SecondProof/End.lean) uses the [split reduction](QINilpotent/PaperII/ShortSplit/Theorem.lean) and the five diagram tests in higher rank, and the [rank-one conclusion](QINilpotent/PaperII/LargeCycle/Theorem.lean) otherwise. [SecondProof.aff_main](QINilpotent/PaperII/SecondProof/Global.lean) has the same hypotheses as the first proof. Neither the first proof endpoint nor the volume argument occurs among the imports of the second proof.


* [Presentation.Relations](QINilpotent/PaperII/SymbolPresentationIdeal/Basic.lean) is the homogeneous component of \(I/[\mathfrak f,I]\), with \(I\) the kernel of evaluation on the complex free Lie algebra. The [graded Hopf isomorphism](QINilpotent/PaperII/SymbolPresentationHopf/Isomorphism.lean) and [equivariance](QINilpotent/PaperII/SymbolPresentationHopf/Action.lean) transfer the statement on weights to this quotient. [Homogeneous lifts generate the ideal](QINilpotent/PaperII/SymbolPresentationIdeal/Generate.lean). The condition on larger degrees in [NoHigher](QINilpotent/PaperII/SymbolPresentationWeight/Basic.lean) ranges over every weight.

* [Coordinates and order](QINilpotent/PaperII/SymbolPresentationWords/Theorem.lean) identify the order on losses with coefficientwise comparison of the unique natural simple-root coordinates. [Formula.simple](QINilpotent/PaperII/SymbolPresentationWords/Simple.lean) identifies the only possible word of simple loss. [Equivariant lifts](QINilpotent/PaperII/SymbolPresentationSplit/Theorem.lean) can be chosen in every degree. [Descent](QINilpotent/PaperII/SymbolPresentationDescent/Theorem.lean) and [nilpotence of the image](QINilpotent/PaperII/SymbolPresentationDescent/Nilpotent.lean) give the target test for quadratic or cubic relations.

* The [intrinsic metric](QINilpotent/PaperII/AuditLength/Theorem.lean) induces the original manifold topology. [Audit.projected_degree](QINilpotent/PaperII/AuditDegree/Theorem.lean) proves that the absolute degree of the projected map is one and gives the signed push-forward on relatively compact Borel sets. The [completed Haar measure formulation](QINilpotent/PaperII/AuditMeasure/Details.lean) includes the general domains in red:extension and short:endleaf.

* The diagram reduction takes [explicit wall estimates](QINilpotent/PaperII/AuditWalls/Input.lean), so that the [second proof](QINilpotent/PaperII/AuditWalls/Short.lean) can establish them from its own face and marking results. The [dependency check](Verify.lean) verifies this separation on the actual proof terms.

## Paper I

### §2, the stationary hull

* [The smoothing formulae](QINilpotent/PaperI/HullPatch/Realise.lean) and [the closed family](QINilpotent/PaperI/HullClosure/System.lean) apply to arbitrary uniform families of word quasi-isometries. [A compact model](QINilpotent/PaperI/HullClosure/Model.lean) carries the continuous action and the jets. [Motion.ergodic_probability](QINilpotent/PaperI/HullMeasure/Ergodic.lean) gives an ergodic law on the model by cyclic averaging and extremality. [Hull.stationary_word](QINilpotent/PaperI/HullEndpoint/Theorem.lean) and [Hull.stationary_metric](QINilpotent/PaperI/HullEndpoint/Metric.lean) give the marked cocycle, all moments, regularity, compact bounds, word estimates and joint measurability. These constructions need no external input.

* [Shift.strong](QINilpotent/PaperI/MeasurableAction/Shift.lean) gives strong continuity of the Koopman action on a general probability space from joint measurability. [RegularHull](QINilpotent/PaperI/RegularHull/Data.lean) uses the hypotheses on the original maps, their logarithmic derivatives at the identity, the rebasings and the ergodic action. [Compact bounds](QINilpotent/PaperI/RegularHull/Logarithm.lean), [the derivative along a segment](QINilpotent/PaperI/RegularHull/Segment.lean), [strong convergence in every finite moment](QINilpotent/PaperI/RegularHull/Jet.lean) and [the first-layer estimate](QINilpotent/PaperI/RegularHull/Field.lean) give [the stationary data](QINilpotent/PaperI/RegularHull/Stationary.lean). [RegularHull.th_main and RegularHull.intro_ideal](QINilpotent/PaperI/RegularHull/Theorem.lean) now start directly from this hull. The velocity agrees almost everywhere with the prescribed jet in every direction. Only uniform bounds of order one are needed.

### §2, common cuts

* [Cuts.le_cuts](QINilpotent/PaperI/CutTwist/Conclusion.lean) proves le:cuts in a real Hilbert space for a strongly continuous orthogonal action of a group in exponential coordinates with a central filtration. The excluded subspace is the invariant subspace, which is the space of constants in an ergodic scalar action. There is no separability condition on the Hilbert space. The statement even allows forms with invariant components.
* [The scalar splitting](QINilpotent/PaperI/CutRoot/Split.lean) uses a norm-convergent iteration on real operators. [The residual spaces](QINilpotent/PaperI/CutSpaces/Tower.lean) are formed by removing a summand for one group difference at a time. [Strong convergence](QINilpotent/PaperI/CutSpaces/Strong.lean) follows by induction up the central series and Pythagoras. [The integrated version](QINilpotent/PaperI/CutPrimitive/Common.lean) also works for arbitrary second countable nilpotent groups, including unipotent twists.
* [Smooth test vectors](QINilpotent/PaperI/CutTests/Separate.lean) separate points by Haar convolution. [The moving frame](QINilpotent/PaperI/CutFlow/Closed.lean) and [line integration](QINilpotent/PaperI/CutIntegral/Increment.lean) produce an actual group cocycle from a scalar one-form closed in the weak sense. [Engel's theorem](QINilpotent/PaperI/CutTwist/Engel.lean) and [extension on rows](QINilpotent/PaperI/CutTwist/Solve.lean) prove the twisted primitive equation for **any** admissible scalar cuts. The action on rows is contragredient, hence the minus sign when a term is moved to the left of the primitive equation.

### §2, the second marking

* [The graph identity](QINilpotent/PaperI/CutGraph/Extend.lean) extends any fixed finite weak derivative identity to the first derivative graph. Test it on averages, move each derivative across the inner product, then use separation by scalar test functions. [The bracket expectation](QINilpotent/PaperI/MarkRows/Expect.lean) identifies the contraction on fields with the integral of the pointwise bilinear map.
* [Change.le_gaugemark](QINilpotent/PaperI/MarkAverage/Conclusion.lean) proves le:gaugemark for gauged velocities in the row model of real \(L^2\). [Projection of the logarithmic formula](QINilpotent/PaperI/MarkGauge/Log.lean) fixes the signs. [Averaging](QINilpotent/PaperI/MarkAverage/Average.lean) and [the cut identity](QINilpotent/PaperI/MarkGauge/Compare.lean) give the vanishing error tested against each covector. The assumptions are the first derivative and logarithmic transformation laws, the first projection of the fluctuation, the relation between the two brackets and the primitive equations.
* [Mark.co_second](QINilpotent/PaperI/MarkCut/Second.lean) constructs the Lie map in an abelian layer extension under the mean curvature and representation identities. [The correction](QINilpotent/PaperI/MarkCut/Correction.lean) proves the exact product identity at each cut.
* [The weak Maurer–Cartan equation](QINilpotent/PaperI/MarkMC/Equation.lean) gives the mean equation by testing against constants. [Its centred version](QINilpotent/PaperI/MarkMC/Centred.lean) keeps the quadratic term explicitly. [Projection to the first layer](QINilpotent/PaperI/MarkMC/First.lean) proves both parts of eq:mean from the almost sure ideal constraint.
* [The two subquotients](QINilpotent/PaperI/MarkPiece/Piece.lean) admit arbitrary linear coordinates with a section. In particular one may take the actual quotients using `Piece.standard`. [The action](QINilpotent/PaperI/MarkPiece/Action.lean), [equivariant bracket](QINilpotent/PaperI/MarkPiece/Bracket.lean), [curvature identity](QINilpotent/PaperI/MarkPiece/Mean.lean) and [primitive](QINilpotent/PaperI/MarkPiece/Primitive.lean) all descend to these subquotients.
* [MC.co_second](QINilpotent/PaperI/MarkPiece/Second.lean) proves co:second in \(\mathfrak h/N_3\) for each attained ideal of a finite-dimensional nilpotent Lie algebra. The inputs are a strongly continuous ergodic orthogonal action fixing constants, a weak Maurer–Cartan form, any common cuts and one extension of the limit defined on all coordinate sequences in the statement. Neither the convergence of these sequences nor a choice of a particular extension is required.
* [Change.marked_small](QINilpotent/PaperI/MarkSmall/Conclusion.lean) gives th:main when an attained ideal has \(N_3=0\). [Compatibility of projections](QINilpotent/PaperI/MarkSmall/Compare.lean) and [the first marking](QINilpotent/PaperI/MarkSmall/First.lean) give the inputs of le:gaugemark. The limit on the prescribed domain is extended to the correction before applying [the isomorphism criterion](QINilpotent/PaperI/MarkSmall/Equiv.lean). [Mark.class_two](QINilpotent/PaperI/MarkSmall/ClassTwo.lean) applies this to the original velocity for a two-step target. These results start with the weak Maurer–Cartan equation, stationarity, the common cuts, equal dimensions, and surjectivity of the mean first marking. The last two facts follow from [Velocity.on_ordinary](QINilpotent/PaperI/FirstVelocity/Ambient.lean) for a stationary family with the stated metric bounds, using a surjective first projection.

### §2, the inner subgroup

* [MC.firstMap](QINilpotent/PaperI/InnerIdeal/Actual.lean) gives a [surjective Lie map modulo the second intrinsic term](QINilpotent/PaperI/InnerIdeal/Inner.lean). The inner ideal has the dimension of the attained ideal when the source and target dimensions agree. [The inner marking](QINilpotent/PaperI/InnerIdeal/Marking.lean) is onto, kills inner brackets and satisfies eq:intertwine. [The subgroups](QINilpotent/PaperI/InnerIdeal/Subgroups.lean) include the inverse image of any subspace, with its additive marking. [Long products of the action](QINilpotent/PaperI/InnerIdeal/Action.lean) vanish by the ambient lower central series.
* [MC.conditional](QINilpotent/PaperI/InnerIdeal/Invariants.lean) proves conditional mean zero on the inner subgroup by common cuts. The same proof gives orthogonality to flow invariants for every row annihilating the action in that direction. This minor change of order is recorded in [REPAIRS.md](REPAIRS.md).
* [Transport](QINilpotent/PaperI/InnerIncrement/Existence.lean) integrates the actual action on the rows by exponentiating a [graph modulo the attained ideal](QINilpotent/PaperI/InnerAction/Logarithm.lean) and descending the adjoint action. [The moving primitive](QINilpotent/PaperI/InnerIncrement/Primitive.lean) gives exact integral identities on a cut. The [strong limits](QINilpotent/PaperI/InnerIncrement/Limits.lean) give eq:reversed, including [physical differentiation and the restriction to the inner subgroup](QINilpotent/PaperI/InnerIncrement/Actual.lean). [The untwisted rows](QINilpotent/PaperI/InnerIncrement/Identify.lean) agree with the fourth-moment increments in the hypothesis of le:cycle.

### §2, intrinsic scaling

* [The sublinear estimate in Hilbert space](QINilpotent/PaperI/ScaleSmall/Little.lean) is obtained directly from the integrated common cuts, uniformly on powers of any fixed compact set. [Cauchy–Schwarz](QINilpotent/PaperI/ScaleSmall/Interpolation.lean) and [the closedness of moment balls](QINilpotent/PaperI/ScaleSmall/Closed.lean) yield [eq_little](QINilpotent/PaperI/ScaleSmall/LittleAll.lean) for every finite moment of a spatial action. The additive increment is the integral of the stationary velocities. [Flow invariants](QINilpotent/PaperI/ScaleSmall/Flows.lean) and [the inner case](QINilpotent/PaperI/ScaleSmall/Inner.lean) include non-ergodic restrictions. This proves the first part of le:scaling. The proof in the remaining layers follows below.

* [Intrinsic weights](QINilpotent/PaperI/ScaleLayers/Series.lean) use the actual lower central series. [Dilation](QINilpotent/PaperI/ScaleLayers/Dilation.lean) is defined for any linear splitting. [Picard iteration](QINilpotent/PaperI/ScaleLayers/Picard.lean) proves that the rescaled product is jointly polynomial in inverse scale and the two scaled arguments. Each iteration gains a term of the series. [Triangularity](QINilpotent/PaperI/ScaleLayers/Triangular.lean) holds at every scale, including zero, and each nonlinear correction vanishes on the diagonal.
* [The graded group](QINilpotent/PaperI/ScaleGraded/Group.lean) is the fibre at inverse scale zero. [Conjugation](QINilpotent/PaperI/ScaleGraded/Conjugation.lean) and [symbols](QINilpotent/PaperI/ScaleGraded/Homogeneous.lean) identify its actual Lie bracket with that of the associated graded algebra. [Generation](QINilpotent/PaperI/ScaleGraded/Generate.lean) proves that conjugates of horizontal vectors span the full logarithmic space.

* [Horizontal words](QINilpotent/PaperI/ScaleWord/Boxes.lean) provide an exact local parametrisation near every point of the graded fibre, continuous in the point and the inverse scale. The [inverse function theorem](QINilpotent/PaperI/ScaleWord/Local.lean) is applied once at the origin after adjoining the inverse scale as a coordinate. This replaces the choice of bounded free representatives.

* [MomentLimit](QINilpotent/PaperI/ScaleMoments/Limit.lean) treats deterministic limits of fields along arbitrary filters. It allows a change of sample point by measure-preserving maps varying with the parameter. [Polynomial substitution](QINilpotent/PaperI/ScaleMoments/Polynomial.lean) uses Hölder for products and includes the reduction to scalar tests. [Automatic local bounds](QINilpotent/PaperI/ScaleCocycle/Bounds.lean) require joint measurability and finite moments at each fixed endpoint. For a prescribed exponent take one higher input exponent controlling the inverse product. Steinhaus gives a neighbourhood of differences between endpoints bounded at this input exponent. The cocycle law bounds the desired moment on the neighbourhood, then at every point by translation.

* [Dyadic rays](QINilpotent/PaperI/ScaleDyadic/First.lean) prove convergence of all coordinates along the product filter of large dyadic scales and arbitrarily varying nearby directions. The input is the scalar sublinear estimate on the first layer, together with the local bounds above. In higher weights, the [contraction](QINilpotent/PaperI/ScaleDyadic/Half.lean) has factor at most one half, and [the error](QINilpotent/PaperI/ScaleDyadic/Gain.lean) vanishes by triangularity and polynomial substitution.

* [Existence](QINilpotent/PaperI/ScaleLimit/Extend.lean) uses the local horizontal words and the dyadic ray theorem. [Continuity](QINilpotent/PaperI/ScaleLimit/Continuous.lean) follows from convergence with moving inputs. [The limit homomorphism](QINilpotent/PaperI/ScaleLimit/Homomorphism.lean) is linear in exponential coordinates and preserves the graded bracket. [Compatibility with doubling](QINilpotent/PaperI/ScaleLimit/Doubling.lean) implies [preservation of every layer](QINilpotent/PaperI/ScaleLimit/Grading.lean), homogeneity and the prescribed horizontal restriction.

* [Intrinsic scaling](QINilpotent/PaperI/ScaleTheorem/Theorem.lean), theorem Cocycle.FirstVelocity.le_scaling, proves the vector form of eq:little, orthogonality to each flow's invariant vectors and the graded limit with the prescribed first block. [Uniformity for all scales](QINilpotent/PaperI/ScaleUniform/Uniform.lean) uses compactness of the scale ratios and works for every finite exponent. The model uses a jointly measurable logarithmic cocycle with finite endpoint moments, a strongly continuous spatial action and the first velocity integral identity in scalar coordinates, with zero conditional mean of the error. The proof does not need bounds on higher velocities or ergodicity. The passage from a regular hull and from its gauges to these data is a separate application.

* [Intrinsic coordinate bounds](QINilpotent/PaperI/BallCoordinates/Upper.lean) for word balls follow by splitting each word into two halves. [Local word length bounds](QINilpotent/PaperI/BallCoordinates/Short.lean) in the opposite direction use the horizontal charts. [Vanishing](QINilpotent/PaperI/BallCoordinates/Vanish.lean) identifies convergence to zero in rescaled coordinates with sublinear word length along arbitrary filters of dyadic scales. The criterion is stable under a fixed multiplicative and additive loss.

* [Graded comparison](QINilpotent/PaperI/GradedComparison/Surjective.lean) proves that the graded limit is bijective and that the two algebras have the same dimension under uniform word quasi-isometry bounds. The [sample filter](QINilpotent/PaperI/GradedComparison/Samples.lean) consists of events whose probabilities tend to one. Convergence on each fixed input holds along this filter by convergence in measure. For surjectivity take a cluster point of the [bounded scaled preimages](QINilpotent/PaperI/GradedComparison/Choice.lean) and use the upper bound to allow moving inputs. This avoids passing to an almost sure subsequence on a countable dense set.

* [Riemannian subdivision](QINilpotent/PaperI/CoarseMetric/Riemannian.lean) is obtained from the path-length definition in Mathlib by cutting a nearly minimising path. [Compact balls](QINilpotent/PaperI/CoarseMetric/ClosedBalls.lean) and [word bounds](QINilpotent/PaperI/CoarseMetric/Metric.lean) then give [the isomorphism](QINilpotent/PaperI/CoarseMetric/Isomorphism.lean) for the left-invariant distances and quasi-isometry inequalities of Paper I.

* [Differentiation in all finite moments](QINilpotent/PaperI/VelocityLimits/Rate.lean) works with almost-everywhere representatives. [Polynomial substitution](QINilpotent/PaperI/VelocityLimits/Chain.lean) uses a polynomial extension of the directional difference quotient across zero. [Spatial translations](QINilpotent/PaperI/VelocityLimits/Translation.lean) are differentiable in all finite moments if the field and its strong Hilbert derivative have all these moments. This follows by [averaging translates](QINilpotent/PaperI/VelocityLimits/Orbit.lean) and [interpolating](QINilpotent/PaperI/VelocityLimits/Upgrade.lean).

* [Velocity](QINilpotent/PaperI/FirstVelocity/Log.lean) only prescribes the derivative of the logarithm at the identity, in all finite moments along each exponential line. [Integration of scalar tests](QINilpotent/PaperI/FirstVelocity/Segment.lean), [factorisation of the mean](QINilpotent/PaperI/FirstVelocity/Source.lean) and [centring](QINilpotent/PaperI/FirstVelocity/Centred.lean) give the input to [intrinsic scaling](QINilpotent/PaperI/FirstVelocity/Scaling.lean). Ergodicity enters only to obtain the orthogonality condition for the first-layer error. [Velocity.comparison](QINilpotent/PaperI/FirstVelocity/Ambient.lean) gives the graded isomorphism for the original cocycle with a stationary ergodic velocity and common metric quasi-isometry bounds, including the dimension and first-marking inputs to Mark.class_two. [GradedLimit.iso and GradedLimit.ker](QINilpotent/PaperI/FirstVelocity/Generate.lean) give the purely algebraic part of the inner comparison.

* [Rebasing](QINilpotent/PaperI/GaugeVelocity/Rebase.lean) only requires the Hilbert action on representatives. [Changing the cocycle](QINilpotent/PaperI/GaugeVelocity/Transform.lean) preserves the product identity, and [the derivative](QINilpotent/PaperI/GaugeVelocity/Derivative.lean) is the stated sum of the adjoint term and the left logarithmic derivative. [Velocity.exists_gauged](QINilpotent/PaperI/GaugeVelocity/Law.lean) gives existence and uniqueness of the transformed linear field. [Acts.transform](QINilpotent/PaperI/GaugeVelocity/Local.lean) gives all three inputs needed for applying scaling after a weak change of gauge, including local moment bounds. Here the fixed-field estimates are for each finite exponent separately. The quantitative fixed-field estimates are treated below. The proof of the weak Maurer–Cartan equation follows below.

* [Differentiation after translation](QINilpotent/PaperI/VelocityRestriction/Translate.lean) gives the full logarithmic derivative on every exponential line. [Tangency to an ideal](QINilpotent/PaperI/VelocityRestriction/Ideal.lean) and [scalar separation](QINilpotent/PaperI/VelocityRestriction/Closed.lean) show that the cocycle takes values in the exponential target subgroup at each fixed endpoint. [A linear retract](QINilpotent/PaperI/VelocityRestriction/Retract.lean) gives representatives defined everywhere. [Restriction](QINilpotent/PaperI/VelocityRestriction/Inheritance.lean) preserves the action, the moment estimates and the velocity in the intrinsic coordinates.

* [Intrinsic commutators](QINilpotent/PaperI/InnerScaling/Second.lean) and [restricted fluctuations](QINilpotent/PaperI/InnerScaling/Means.lean) identify the two first layers. [Conditional centring and surjectivity](QINilpotent/PaperI/InnerScaling/Attained.lean) give the inputs of [the restricted comparison](QINilpotent/PaperI/InnerScaling/Compare.lean). [Velocity.grinner](QINilpotent/PaperI/InnerScaling/Theorem.lean) proves eq:grinner for each attained ideal, with dimension equality, the first marking, common cuts and the weak Maurer–Cartan equation. It gives the graded isomorphism as an actual scaling limit and identifies the kernel of the first marking with the intrinsic commutator subalgebra.

* [Derivations on the graded algebra](QINilpotent/PaperI/OuterGraded/Leibniz.lean) satisfy the same product rule. [Intertwining on generators](QINilpotent/PaperI/OuterGraded/Extend.lean) suffices for all levels. [The outer action](QINilpotent/PaperI/OuterGraded/Adjoint.lean) is obtained directly by restricting the ambient adjoint action. It vanishes on the ideal. [Velocity.grinner_equivariant](QINilpotent/PaperI/OuterGraded/Inner.lean) gives the comparison and its compatibility with these actions for all splittings of the intrinsic series.

* [Relative velocities](QINilpotent/PaperI/VelocityPolynomial/Relative.lean) split into the difference of the two left velocities and a polynomial correction. [Its first variation on the diagonal](QINilpotent/PaperI/VelocityPolynomial/Diagonal.lean) is exactly the Lie bracket. [The cocycle case](QINilpotent/PaperI/VelocityPolynomial/Variation.lean) requires only continuity in the finite moments of the translated velocity and the velocity in a moving direction.

* [The rebased logarithm](QINilpotent/PaperI/VelocityMC/Rebasing.lean) is the relative displacement of two curves with known left velocities. [The generator identity](QINilpotent/PaperI/VelocityMC/Graph.lean) holds in the Hilbert space at each endpoint. [Velocity.mc](QINilpotent/PaperI/VelocityMC/Theorem.lean) proves the weak Maurer–Cartan equation by differentiating against smooth tests. This also applies to the gauged family, without a separate smoothing hypothesis. See [REPAIRS.md](REPAIRS.md) for the calculation.

* [Velocity.marked](QINilpotent/PaperI/StationaryVelocity/Metric.lean) assembles the data proved for a stationary ergodic family of uniform metric quasi-isometries. These data [survive an unbounded change of gauge](QINilpotent/PaperI/StationaryVelocity/Gauge.lean) when the gauge logarithm and its first derivatives have all finite moments. [Marked.grinner](QINilpotent/PaperI/StationaryVelocity/Comparison.lean) supplies the equivariant comparison for each attained ideal.
* [Marked.step_two](QINilpotent/PaperI/StationaryVelocity/Rigidity.lean) proves the marked statement for a two-step target with these data and arbitrary common cuts. [Marked.of_third_zero and Marked.of_detection](QINilpotent/PaperI/StationaryVelocity/Endpoint.lean) give the conclusion for a centred gauge if the third intrinsic term vanishes, or more generally if it is central and the required separating rows satisfy the growth bounds. All three results allow any linear extension on a domain containing the required sequences. For general nilpotent targets the proofs of [centrality](QINilpotent/PaperI/UpperPair/Class.lean) and [the one-third estimates](QINilpotent/PaperI/MaximalJoint/Windows.lean) occupy §§14–16. The construction of regular ergodic data is given above.

* [Actual layer projections](QINilpotent/PaperI/OrdinaryLayers/Ordinary.lean) for an arbitrary splitting give the ordinary marking data, including the second bracket. [Velocity.unique_extension and Velocity.rigid_two](QINilpotent/PaperI/OrdinaryLayers/Ambient.lean) prove uniqueness of the graded extension of the first marking in the introduction, and the full marked conclusion in class two for the stationary cocycle model with the metric bounds.

* [Polynomial costs](QINilpotent/PaperI/PolynomialMoments/Cost.lean) encode the convention of eq:poly at all real finite exponents \(p\ge2\). [Hölder](QINilpotent/PaperI/PolynomialMoments/Holder.lean) and [polynomial substitution](QINilpotent/PaperI/PolynomialMoments/Product.lean) give closure under BCH. [The gauge formula](QINilpotent/PaperI/PolynomialMoments/Gauge.lean) preserves the bounds on the velocity if the original velocity, the logarithm and its derivatives have polynomially bounded moments.

* [Gauges](QINilpotent/PaperI/Gauges/Log.lean) are logarithmic representatives carrying eq:poly together with each directional derivative. [Products and inverses](QINilpotent/PaperI/Gauges/Operations.lean) preserve this property, as do all polynomial maps. The definition agrees with the [first derivative graph](QINilpotent/PaperI/Gauges/Graph.lean) by strong continuity. [Gauge.graph](QINilpotent/PaperI/Gauges/Directions.lean) recovers a single linear field of derivatives by separation against smooth tests.

### §3, differential systems

* [Estimates.character](QINilpotent/PaperI/EstimateCharacter/System.lean) proves le:char for a finite homogeneous system of weak equations. Test complex values by real projections. The same argument applies to [bounded and square estimates](QINilpotent/PaperI/EstimateTests/Square.lean). [Pure powers](QINilpotent/PaperI/EstimateCharacter/Powers.lean) suffice. The [right derivative decomposition](QINilpotent/PaperI/EstimateFlux/Right.lean) keeps zero mass if the first generator moments vanish.
* [The monic identity](QINilpotent/PaperI/EstimateMonic/Projection.lean) holds in the presented module, with the indicated homogeneous coefficients in the algebra generated by brackets ending in a distinguished letter. The [ascending chain proof](QINilpotent/PaperI/EstimateIdeal/Noetherian.lean) uses the filtration by word length. [Estimates.monic](QINilpotent/PaperI/EstimateMonic/Theorem.lean) and its real version give le:monic. These results concern estimates with a uniform majorant for the kernels. The passage to such a majorant belongs to the transfer estimates.

* [Weighted lists](QINilpotent/PaperI/ListLetters/Weighted.lean) have contraction on all layers for arbitrary strictly positive real exponents. The [compact maximal estimate](QINilpotent/PaperI/ListTransfer/Compact.lean) and [square estimates](QINilpotent/PaperI/ListTransfer/Sequence.lean) supply the transfer bounds. [Shifted tests](QINilpotent/PaperI/ListInside/Shifted.lean) and [dominated tests](QINilpotent/PaperI/ListInside/All.lean) put the kernel supremum inside the mixed norm. The common majorant follows from a compact integral representation obtained by integrating twice in each chart coordinate. This also covers the partial sums in §4.

* [Transfer.listchange and listchange_zero](QINilpotent/PaperI/ListChange/Theorem.lean) prove le:listchange for intertwining homomorphisms, with arbitrary finite lists of differential terms at each scale. High estimates allow a sufficiently long prefix. Bounds on arbitrary compact tests pass directly.

* [Energy.fixed_rows](QINilpotent/PaperI/EstimateEnergy/Fixed.lean) gives the estimate used in the classification. Both applications have a time derivative and every auxiliary direction has a second derivative estimate. The [proof](HEAT-ESTIMATE.md) uses local averages, cancellation and nested balls. [Energy.trace_on_list and Energy.drift_on_list](QINilpotent/PaperI/EstimateEnergy/Potentials.lean) give the cases used in [§11](QINilpotent/PaperI/TraceHeat/Inversion.lean) and [§14](QINilpotent/PaperI/UpperInversion/Theorem.lean).

The following more general inversion and time-letter theorems retain an explicit heat kernel hypothesis.

* [Heat.inversion_positive](QINilpotent/PaperI/HeatSymmetry/Theorem.lean) gives le:heat for any real word expression of a homogeneous positive Rockland operator. The imaginary part of the quadratic form gives symmetry on compact tests. [Matrix coefficients near the identity](QINilpotent/PaperI/HeatSymmetry/Coefficient.lean) show that symmetrising the word expression preserves the action on smooth vectors in every unitary representation.

* [Heat.inversion_random](QINilpotent/PaperI/HeatRandom/Theorem.lean) proves le:heat with [one explicit journal input](EXTERNAL_RESULTS.md). The distribution is weakly measurable and has fixed finite Schwartz order with an almost surely finite random bound. The statement takes the supremum over tests outside the moment norm on both sides. [Uniform.raw_high and Uniform.outside_of_raw](QINilpotent/PaperI/AuditUniform/Theorem.lean) justify the change to simultaneous inequalities. The proof of [localisation](QINilpotent/PaperI/HeatRandom/Localise.lean) avoids any moment condition on non-cancelling tests.

* [Heat.inversion and Heat.inversion_scaled](QINilpotent/PaperI/EstimateFR/Inversion.lean) give the versions for families represented in \(L^2\), as used later in the paper. The normalisation in [scaled](QINilpotent/PaperI/EstimateRaw/Scale.lean) is \(\alpha=q^J>0\) for any height \(J\). The scale ratio \(q>1\) may be a root of two. The positive-time heat equation for convolutions, passage to Schwartz tests and summation over scales are proved in Lean.

* [Heat.input_iff](QINilpotent/PaperI/HeatHaar/Theorem.lean) reduces the supplementary heat input to non-trivial groups with Lebesgue measure in an adapted basis. The [universe of the representation spaces](QINilpotent/PaperI/HeatRepresentations/Theorem.lean) is immaterial.

* [Heat.time_letter_random](QINilpotent/PaperI/AuditTime/Fixed.lean) and [Heat.Drift.time_letter_random](QINilpotent/PaperI/AuditTime/Theorem.lean) prove co:time on random distributions with the pointwise-in-test inequalities of the manuscript.

* [Heat.time_letter](QINilpotent/PaperI/EstimateTime/Fixed.lean) and [Heat.Drift.time_letter_unit](QINilpotent/PaperI/EstimateDrift/Theorem.lean) prove co:time, including the case with the time letter omitted. The sum of powered squares is [positive Rockland](QINilpotent/PaperI/EstimateTime/Rockland.lean) by a proof on smooth vectors. In the case of random drift the change of variables acts on a single heat octave. The distributional equation retains the commutators with their original signs.

* [Potential.of_list and Potential.free](QINilpotent/PaperI/EstimatePotential/Theorem.lean) construct the fixed finite order realisation from continuity and one polynomial box estimate. [Heat.time_on_list and Heat.Drift.time_on_list](QINilpotent/PaperI/EstimatePotential/Time.lean) apply co:time with precisely these data.

### §4, returns and integrals on a flow

* [SplitCost.replacement](QINilpotent/PaperI/AreaCosts/Rules.lean) gives le:replacement for any measurable interval quantity with the stated moment and defect bounds. [Moving windows](QINilpotent/PaperI/AreaReplacement/Exchange.lean) replace the random grid, as described in [REPAIRS.md](REPAIRS.md). The [field](QINilpotent/PaperI/AreaReplacement/Field.lean) has polynomial moment bounds, and the [replacement error](QINilpotent/PaperI/AreaReplacement/Theorem.lean) retains the exponent of the split defect. [The integral estimates](QINilpotent/PaperI/AreaCosts/Theorem.lean) give eq:areas on a single arm, measured in physical time.

* [Areas.affine](QINilpotent/PaperI/AreaHigh/Theorem.lean) gives le:affine for ordinary increments with an initial box bound, as in the standing polynomial moment convention. It includes the maximal and square bounds, a square remainder on each compact box and the product with a shifted fixed field. The translated averaging kernel corrected by the generator derivatives has zero mass and first moments. This gives a direct remainder estimate.

* [Returns.power](QINilpotent/PaperI/ReturnWindow/Power.lean) gives the physical flow estimate and [Returns.windows](QINilpotent/PaperI/ReturnWindow/Fields.lean) gives one sequence of stationary fields for all the eligible letters. At height zero [Returns.primitive](QINilpotent/PaperI/ReturnWindow/Endpoint.lean) constructs the stationary primitive for the whole generated group. This proves th:return. Invariance of the residual follows from finite differences.
* [PhysicalRow.area](QINilpotent/PaperI/AreaPhysical/Theorem.lean) applied to [Areas.actual_row](QINilpotent/PaperI/AreaRows/Actual.lean) proves le:area. It includes the product with the shifted velocity, the doubled letter in the derived algebra and the estimates with the doubled letter omitted.

* [Returns.le_drift](QINilpotent/PaperI/AuditDrift/Theorem.lean) obtains the drift for increments with integrable high pairings by constructing a continuous approximation on a fixed scale.

* [Returns.drift and drift_power](QINilpotent/PaperI/ReturnDrift/Theorem.lean) prove le:drift for a nonadditive increment with the specified cost on two boxes. A second derivative bound along each fixed line yields list invariance of the limiting slope.

### §5, the least attained ideal

* [Attainment](QINilpotent/PaperI/Attainment/Fields.lean) is defined using the actual adjusted logarithmic cocycle. [Marked.twist](QINilpotent/PaperI/Attainment/Produce.lean) produces its unique velocity field, with an explicit passage to and from the weak formulation of a gauge change. [Twisted.between](QINilpotent/PaperI/Attainment/Relative.lean) computes the relative gauge derivative in every finite moment.

* [RelativeGauge](QINilpotent/PaperI/RelativeGauge/Compare.lean) proves constancy of the relative logarithm modulo an ideal containing the two discrepancies. This uses [one further central step](QINilpotent/PaperI/RelativeGauge/Sums.lean) and [ergodicity](QINilpotent/PaperI/RelativeGauge/Constant.lean), as recorded in [REPAIRS.md](REPAIRS.md).

* [Marked.intersection](QINilpotent/PaperI/LeastIdeal/Intersection.lean) adjusts the second gauge by a constant and uses a linear lift modulo the second ideal. [Marked.least_lie](QINilpotent/PaperI/LeastIdeal/Least.lean) proves existence and uniqueness of the least attained Lie ideal, the first assertion of le:least, for the marked stationary cocycle. Gauge independence of the inner ideal and of the descending chain is a separate assertion.

* [Marked.least_realising](QINilpotent/PaperI/CentredGauge/Realisation.lean) supplies a gauge with polynomial moment bounds for its logarithm and all first derivatives, centred on ordinary abelianisation. [Marked.of_attained_small](QINilpotent/PaperI/CentredGauge/Endpoint.lean) proves marked rigidity if **any** attained ideal has zero third term. Marked.of_least_detection reduces the general case to centrality and detection just for centred realisations of the least ideal.

* [Twisted.intrinsic](QINilpotent/PaperI/ChangeMarking/Law.lean) proves the change formula modulo the second term for an ideal-valued relative gauge. [Twisted.compare](QINilpotent/PaperI/ChangeMarking/Normalise.lean) absorbs the first-layer mean into the constant factor and identifies the two mean markings up to fixed conjugation. [The inner ideal and subgroup](QINilpotent/PaperI/ChangeMarking/Inner.lean) are therefore independent of the gauge for **every** attained ideal. [Twisted.increment](QINilpotent/PaperI/ChangeMarking/Increment.lean) gives the change of the actual first increment on that subgroup. For the chain in le:least one also needs the first gain in le:conj.

* [Families](QINilpotent/PaperI/Families/Scale.lean) gives a uniform word argument for the conjugation estimates. The group is allowed to be a subgroup of an arbitrary product, indexed here by the scales. [Finite Lie generation](QINilpotent/PaperI/Families/Hull.lean), [finite evaluation](QINilpotent/PaperI/Families/Transfer.lean) and [the adjoint orbit](QINilpotent/PaperI/Families/Difference.lean) show that the relative product \(\exp(-x)\exp(x+y)\) belongs to this subgroup whenever it contains the lines on the iterates of \(\operatorname{ad}_x\) applied to \(y\). Balancing the lengths of those letters will allow a strict gain for the mixed terms.

* [PowerCost](QINilpotent/PaperI/PowerCost/Scale.lean) tracks strict power gains with the exponent chosen before the moment order. [compare_gains](QINilpotent/PaperI/PowerCost/Compare.lean) shows how two choices of length give a strict gain for both leading terms, by [summing the defect from infinity](QINilpotent/PaperI/PowerCost/Telescope.lean). The only qualitative limit needed here is sublinear growth for each fixed moment.

* [Length.principal](QINilpotent/PaperI/LengthCost/Principal.lean) isolates a single leading logarithmic letter up to a strict gain, using the subgroup of families of smaller cost. All comparison constants obey eq:poly.

* [Comparison.gains](QINilpotent/PaperI/ConjugationPower/Descend.lean) treats the two polynomial expansions of a conjugated long segment. It proves strict gains in every positive degree by descending induction, under the explicit scalar inequalities in [Comparison](QINilpotent/PaperI/ConjugationPower/Data.lean).

* [Transported row expansion](QINilpotent/PaperI/RowCosts/Forward.lean) and [forward_power](QINilpotent/PaperI/RowCosts/Bound.lean) prove the polynomial bound for a single forward increment from polynomial moment bounds on its stationary velocities, using only scalar-tested derivatives of the row action.

* [conjugation_gain](QINilpotent/PaperI/ForwardConjugation/Compare.lean) proves both a gain on a row of the action and a gain along a source bracket with an inner direction. [action_gain](QINilpotent/PaperI/ForwardConjugation/Actual.lean) gives the former for the actual inner error on every ray. See [REPAIRS.md](REPAIRS.md) for the argument.

* [Intrinsic powers](QINilpotent/PaperI/WordPower/Intrinsic.lean) pass from estimates in each direction to a common exponent for all compact word balls, and conversely. This uses one [local word](QINilpotent/PaperI/WordPower/Local.lean) and fixed [roots](QINilpotent/PaperI/WordPower/Dyadic.lean). [action_gain_on](QINilpotent/PaperI/WordPower/Action.lean) gives the strict gain for each row of the action on the full inner subgroup.

* [Residual](QINilpotent/PaperI/Residual/Fixed.lean) proves the first assertion of le:conj. The common strict gain on the quotient by the fixed space follows from a finite basis of its annihilator. The [chain](QINilpotent/PaperI/Residual/Chain.lean) descends and stabilises, and every term from the first onwards lies in the fixed space.

* [Marked.le_conj](QINilpotent/PaperI/CommutatorPower/Theorem.lean) proves both assertions for every attained ideal with polynomial moments of the velocity. [Marked.after_gauge and Marked.after_moments](QINilpotent/PaperI/CommutatorPower/Gauge.lean) give these data for any admissible change from a marked field with polynomial moments. In the second assertion the rows killing the action give additive cocycles on the entire source. The [first kernel](QINilpotent/PaperI/CommutatorPower/First.lean) is the derived algebra by the graded comparison. The [weighted estimate](QINilpotent/PaperI/CommutatorPower/Weights.lean) there gives exponent one half.

* [Marked.least_lie](QINilpotent/PaperI/LeastIdeal/Least.lean) and [Marked.independent](QINilpotent/PaperI/InnerFixed/Least.lean) give le:least, with gauge independence for every attained ideal. [Twisted.inner_ae](QINilpotent/PaperI/InnerLog/Actual.lean) identifies the centred integral with a row of the actual gauged cocycle on the inner subgroup. Its [change](QINilpotent/PaperI/InnerFixed/Compare.lean) on corresponding rows is a fixed coboundary. The [adjoint action](QINilpotent/PaperI/InnerFixed/Outer.lean) fixes the residual directions pointwise. Comparing each chain with the other by inclusion avoids a choice of inverses on the quotient.

* [Marked.minimality](QINilpotent/PaperI/Minimality/Theorem.lean) rules out a non-zero primitive row annihilating the action. The correction takes values on one line. [Twisted.remove_row](QINilpotent/PaperI/Minimality/Remove.lean) uses the unchanged scalar mean, so the proof does not need to centre the primitive before applying the correction.

* [TwoLetters.doubling](QINilpotent/PaperI/TwoLetters/Doubling.lean) and [ScaleLaw.doubling](QINilpotent/PaperI/CostQuotient/Doubling.lean) supply a direct argument towards le:transport. Pass to families of cost at most the critical power modulo all strictly smaller powers. On this quotient [interpolation](QINilpotent/PaperI/CostQuotient/Interpolation.lean) makes every vector with zero second difference fixed. An induction on the upper central series now gives the doubling identity. [Summation](QINilpotent/PaperI/CostQuotient/Gain.lean) converts this into a strict gain for a sublinear row.

* [Motion.Letter.gain](QINilpotent/PaperI/SecondMotion/Gain.lean) applies the doubling argument to a scalar second displacement. The [pairing estimates](QINilpotent/PaperI/FieldCost/Mixed.lean) make the area strictly smaller than the critical power. All intermediate words satisfy the required bounds by [subgroup closure](QINilpotent/PaperI/SecondMotion/Group.lean). The long marking ranges over one isotropic line. The [deterministic bracket cancels](QINilpotent/PaperI/SecondMotion/Read.lean) on doubling.

* [Motion.Along.transport](QINilpotent/PaperI/MotionRay/Transport.lean) gives both gains on individual flows. The [doubling estimate](QINilpotent/PaperI/MotionRay/Dyadic.lean) propagates the linear bound at zero to all positive times, using the [quadratic error](QINilpotent/PaperI/MotionRay/Diagonal.lean) at direct and reciprocal scales. No uniformity in the moment exponent of the initial neighbourhood of zero is needed.

* [Marked.le_transport](QINilpotent/PaperI/MotionOver/Theorem.lean) gives le:transport on the whole second layer for every attained ideal. The [class-two equation](QINilpotent/PaperI/MotionLog/Equation.lean) retains the deterministic bracket. The [starting bounds](QINilpotent/PaperI/MotionLog/Flows.lean) follow from the velocity of the actual cocycle. The [two rays](QINilpotent/PaperI/MotionOver/Pair.lean) may be lifted independently, so this also sees all directions in the kernel of the marking. Scalar annihilation gives the inclusion by [duality](QINilpotent/PaperI/MotionOver/Dual.lean).

* [Marked.co_beta](QINilpotent/PaperI/StableBracket/Theorem.lean) gives all of co:beta for the intrinsic bracket. The [first descent](QINilpotent/PaperI/StableBracket/First.lean) and [second descent](QINilpotent/PaperI/StableBracket/Stage.lean) use only monotonicity and two lengths. [Equivariance](QINilpotent/PaperI/StableBracket/Equivariance.lean) and the exponent one half over the ordinary kernel give the invisible subspace assertion.

### §6, th:flag

* [Tensor weights](QINilpotent/PaperI/FlagInvariant/Conclusion.lean), theorem Flag.th_flag, proves every assertion of th:flag, including the rational internal direct sum, the first and common kernels, both invariance assertions and injectivity on the half layer. The space of automorphism pairs has the topology of pointwise convergence. For the finite-dimensional real vector spaces in the manuscript this is the usual topology on the matrix entries.
* [Finiteness](QINilpotent/PaperI/FlagRigidity/Finite.lean) and [asymmetric weights](QINilpotent/PaperI/FlagFixed/Asymmetric.lean) replace the moving-frame construction by a polynomial separation argument and a fixed point on the jumps of a filtration. [Brouwer](QINilpotent/PaperI/FlagFixed/Brouwer.lean) follows from the smooth degree homotopy already proved in Paper II. The replacement is recorded in [REPAIRS.md](REPAIRS.md).
* [The symmetric limit](QINilpotent/PaperI/FlagLimit/Choose.lean) preserves the weak order and every required equality in one late frame. [Survival](QINilpotent/PaperI/FlagLimit/Survival.lean) retains every original equality witness, even for an arbitrary vector in the first slot. [Upper](QINilpotent/PaperI/FlagInvariant/Upper.lean) includes the infinitesimal form for §8.
### §7, geometric detection

* [The two reductions](QINilpotent/PaperI/IntrinsicTriple/Reduction.lean) identify the two vanishing assertions for the descended tensors. [Common-kernel inputs](QINilpotent/PaperI/IntrinsicTriple/Common.lean) kill fourfold brackets modulo the fifth term, including a bracket between two pairs. The [fourth component](QINilpotent/PaperI/IntrinsicTriple/Fourth.lean) therefore factors in its last two slots on the required subspace. [Descent](QINilpotent/PaperI/IntrinsicTriple/Image.lean) uses co:beta and cyclicity. The [linear projection](QINilpotent/PaperI/IntrinsicTriple/Extend.lean) to the pair of ordinary bracket and evaluation has exactly the required image. Given the first conclusion of th:detect, [slow_third](QINilpotent/PaperI/IntrinsicTriple/SecondStage.lean) also gives the first two vanishing statements in the proof of le:twoslow. The geometric vanishing follows from [th_detect_third](QINilpotent/PaperI/DetectMark/Third.lean) and [th_detect_fourth](QINilpotent/PaperI/DetectMark/Fourth.lean).

* [HorizontalMetric](QINilpotent/PaperI/HorizontalMetric/Stratified.lean) gives a left-invariant homogeneous distance by taking the infimum of lengths of finite horizontal polygons. Its [topology](QINilpotent/PaperI/HorizontalMetric/Metric.lean) is the original one by Baire's theorem and a local estimate for products. The [graded group](QINilpotent/PaperI/HorizontalMetric/Graded.lean) of any ordinary splitting thus carries the stratified structure of Paper II.

* [GradedNorm](QINilpotent/PaperI/GradedNorm/Compare.lean) proves both uniform inequalities comparing word length with the homogeneous norm of the logarithm. [Geometry.word_limit](QINilpotent/PaperI/AmbientCone/Metric.lean) gives a based bilipschitz cone map along any ultrafilter and at any positive scales tending to infinity. The [limit](QINilpotent/PaperI/AmbientCone/Limit.lean) holds at moving inputs and allows arbitrary changes of the map with the scale. Uniform word bounds suffice.

* [Geometry.embedding_onto](QINilpotent/PaperI/ConeEmbedding/Theorem.lean) proves that a bilipschitz embedding of a stratified group into itself is onto. It uses the degree computation in Paper II, with the lower Lipschitz bound passed to tangents before establishing surjectivity.

* [Geometry.based_lift](QINilpotent/PaperI/CurveLift/Existence.lean) gives Lipschitz lifts of arbitrary Lipschitz first paths, with a uniform bound. [Uniqueness](QINilpotent/PaperI/CurveLift/Uniqueness.lean) and [stability](QINilpotent/PaperI/CurveLift/Stability.lean) use Paper II. [Geometry.leaf_equiv](QINilpotent/PaperI/CurveLift/Restriction.lean) shows that the image of a based bilipschitz embedding of a horizontal subgroup is precisely that subgroup as soon as the first projection takes values in the prescribed subspace.

* [Geometry.full_control](QINilpotent/PaperI/HorizontalControl/Curves.lean) gives a uniform Lipschitz bound from the first projection and qualitative line bounds. [Geometry.fibre](QINilpotent/PaperI/HorizontalControl/Fibre.lean) gives the fibre identity of le:liftcone. [Geometry.over_equiv](QINilpotent/PaperI/FibreCover/Uniform.lean) proves bijectivity and both uniform bounds for a lift on the extension. The proof uses [path lifting](QINilpotent/PaperI/FibreCover/Raise.lean) and [injectivity on the kernel](QINilpotent/PaperI/FibreCover/Injective.lean).

* [Geometry.lift_descent](QINilpotent/PaperI/FibreDegree/Theorem.lean) completes the abstract descent and inversion in le:liftcone. [Degree separation](QINilpotent/PaperI/FibreDegree/Diagonal.lean) on the relation subgroup uses linearity there and the Lipschitz bound at both ends of each ray. A [bounded increment](QINilpotent/PaperI/FibreDegree/Bound.lean) then kills the second coordinate. The proof takes as input the detection of kernel elements by the second and third readings, the cubic test and the lift before descent.

* [Geometry.Extension](QINilpotent/PaperI/Extension/Data.lean) realises the auxiliary group from a graded projection to the ordinary group and a linear reading on cubic words through which the ordinary cubic factors. The [quotient](QINilpotent/PaperI/Extension/Strata.lean) retains the ordinary map, the second action and the selected cubic. Its third stratum is [read faithfully](QINilpotent/PaperI/Extension/Reading.lean), and the [separation property](QINilpotent/PaperI/Extension/Separation.lean) required above is proved.

* [Geometry.travel](QINilpotent/PaperI/WordLift/Words.lean) lifts the first path of each word. [Geometry.Extension.word_limit](QINilpotent/PaperI/WordLift/Theorem.lean) passes through the second and third ordinary tests of le:nets. It gives the actual bilipschitz map of the extension with uniform constants, assuming that the first coordinate covers the ordinary base map.

* [Geometry.le_liftcone](QINilpotent/PaperI/ConeIdentification/Theorem.lean) proves le:liftcone with uniform constants over arbitrary families of based word quasi-isometries and all pointwise limits at positive inverse scales tending to zero. The [graded identification](QINilpotent/PaperI/ConeIdentification/Leaf.lean) comes from §2. [Alignment of the source words](QINilpotent/PaperI/ConeIdentification/Source.lean) requires only the prescribed marking on generators. The hypotheses on the scaled first paths are the uniform Lipschitz bound and the vanishing errors in the ordinary tests of le:nets. The derivation from le:nets is given below. The uniform bounds of the stationary hull are now available in §2.

* [Geometry.normal_travel](QINilpotent/PaperI/WordScaling/Blow.lean) and [the two normalisation identities](QINilpotent/PaperI/WordScaling/Coordinates.lean) express the normalised tests in terms of the original path lifts. [Detection.product_four](QINilpotent/PaperI/BCHFour/Product.lean) proves the projected Baker–Campbell–Hausdorff law through bracket length four, including the coefficient of the fourth term used in le:path.

* [Detection.Fast](QINilpotent/PaperI/PathAlgebra/Kernels.lean) isolates the slots of the fourth bracket which vanish, with [both instances](QINilpotent/PaperI/PathAlgebra/Levels.lean) proved. The [pair](QINilpotent/PaperI/PathAlgebra/Top.lean) and [triple](QINilpotent/PaperI/PathAlgebra/Triple.lean) identities separate all lower terms using three linear projections. [Detection.product_at](QINilpotent/PaperI/PathAlgebra/Actual.lean) verifies the truncated law for the actual product in any ideal.

* [Detection.Growth](QINilpotent/PaperI/PathGrowth/Fields.lean) tracks the moment bounds uniformly over all paths of length at most a given scale. [Products](QINilpotent/PaperI/PathGrowth/Bilinear.lean) use Hölder in scalar coordinates. [Bisection.sew](QINilpotent/PaperI/PathGrowth/Uniform.lean) sums a defect of any order greater than one, with a measure-preserving change of base for the second half and polynomial dependence on the moment exponent.

* [Intrinsic logarithms](QINilpotent/PaperI/PathBounds/Log.lean) satisfy the quadratic estimate under the first moment bound and a local estimate. [SlowPath.cubic_error](QINilpotent/PaperI/PathBounds/Top.lean) proves that the difference between the defect of the selected component and the leading cubic law has order at most 14/5, assuming order 7/10 for the first coordinate modulo the fast subspace. This includes the mixed terms of length two and three in the fourth component.

* [Approximation.second](QINilpotent/PaperI/PathComparison/Second.lean) estimates every linear reading of the second layer. [Approximation.action](QINilpotent/PaperI/PathComparison/Action.lean) compares the actions on the whole stable subspace. This permits evaluation on the actual approximating first path without any choice of lift for that path. [Approximation.top](QINilpotent/PaperI/PathComparison/Top.lean) gives the top estimate of le:path from the approximation on the first layer, the local bounds and the two exact laws of the lift.

* [FirstData.approximation](QINilpotent/PaperI/PathStable/Approximation.lean) constructs the adjusted stable first path. [FirstData.compare](QINilpotent/PaperI/PathStable/Compare.lean) gives all four estimates in le:path under the local and first-layer hypotheses and the two lift laws. The second estimate is written in the ambient direct product. The applications to word families and the stationary hull use the constructions above.

* [Geometry.divide_at](QINilpotent/PaperI/WordBisection/Cut.lean) cuts at arbitrary lengths, even inside a letter. The induced [cuts](QINilpotent/PaperI/WordBisection/Origins.lean) preserve both the actual product and the [lifted product](QINilpotent/PaperI/WordBisection/Shift.lean) with the appropriate change of base. [Geometry.travel_bound](QINilpotent/PaperI/WordBisection/Bound.lean) is independent of the number of pieces.

* [Measurability of travel](QINilpotent/PaperI/WordReadings/Measurable.lean) follows by testing the first map on a countable dense sequence. This also handles exceptional sets depending on the input. [Local bounds](QINilpotent/PaperI/WordReadings/Short.lean) and [both exact product laws](QINilpotent/PaperI/WordReadings/Laws.lean) now hold for the actual horizontal lift of any uniformly Lipschitz first-coordinate cocycle.

* [Geometry.pull_on](QINilpotent/PaperI/WordRates/Pull.lean) transfers word powers on a subgroup through a continuous homomorphism, with no piece count in the constant. [Compact bounds](QINilpotent/PaperI/WordRates/Gauge.lean) persist under a stationary gauge with polynomial moments. [Geometry.log_path](QINilpotent/PaperI/WordRates/Log.lean) gives the intrinsic path hypotheses from those bounds and the product law.

* [Geometry.actual_power](QINilpotent/PaperI/WordFirst/Power.lean) identifies the first-coordinate error on words in the marked subgroup with the scalar integral of §5. [Geometry.slow_path](QINilpotent/PaperI/WordFirst/Slow.lean) and [Geometry.actual_first](QINilpotent/PaperI/WordFirst/Adjust.lean) give the intrinsic hypotheses for the gauged cocycle. In ordinary degree one only the [two gauge endpoints](QINilpotent/PaperI/WordFirst/Abelian.lean) enter.

* [Geometry.le_path](QINilpotent/PaperI/WordComparison/Path.lean) proves le:path for an attained marked cocycle after a stationary gauge with polynomial moments, under the stated geometric setup. It takes the homomorphism to the marked subgroup, the original Lipschitz first path, compact bounds for the original cocycle and the compatible pair and triple readings on the source as inputs. The hypotheses on the stable subspace follow from [stable_gain](QINilpotent/PaperI/WordComparison/Stable.lean) and co:beta. The [third](QINilpotent/PaperI/WordComparison/Third.lean) instance needs no extra power bound. The [fourth](QINilpotent/PaperI/WordComparison/Levels.lean) uses the common kernel and the power infimum of th:detect. [PathEstimates.second_layer](QINilpotent/PaperI/WordComparison/Second.lean) gives exactly the simultaneous bracket image as the codomain. Every bound is uniform in the total length, including after any measure-preserving change of base by Growth.shift. The remaining geometric constructions for the main theorem must supply the setup. See [REPAIRS.md](REPAIRS.md) for the argument by bisection.

* [Geometry.projected_ray](QINilpotent/PaperI/WeightedRay/Moment.lean) reads off the leading intrinsic symbol for each linear map killing the next term. [Geometry.advance](QINilpotent/PaperI/WeightedRay/Advance.lean) compares it with a vanishing cubic limit. [RayReading.unique](QINilpotent/PaperI/WeightedRay/Compare.lean) uses integer multiples of the dyadic index so the two scales give exactly the same endpoint.

* [Geometry.normal_first](QINilpotent/PaperI/CubicLimit/First.lean) gives convergence at the ordinary scale from the marking on the generators. [Geometry.travel_cubic](QINilpotent/PaperI/CubicLimit/Lift.lean) passes this to the lift through its continuity on each uniformly Lipschitz family. [Geometry.cubic_reading](QINilpotent/PaperI/CubicLimit/Theorem.lean) identifies the full selected component at this scale using le:path.

* [Geometry.cubic_reading](QINilpotent/PaperI/CubicLimit/Theorem.lean) identifies the cubic limit using le:path. [Geometry.cubic_third and cubic_fourth](QINilpotent/PaperI/CubicRelation/Theorem.lean) give the two lower central inclusions of le:cubicrel. They require a vanishing reading on the given ray. The second application also needs the first inclusion. The comparison uses subsequences of the outer and inner dyadic scales with exactly the same endpoint.

* [Geometry.intrinsic_power](QINilpotent/PaperI/IntrinsicGrowth/Theorem.lean) gives raw growth of every linear reading that kills the next term of the lower central series. The dependence on the moment exponent is polynomial. The [rescaled defect](QINilpotent/PaperI/IntrinsicGrowth/Defect.lean) is a polynomial in the lower layers and the inverse scale. This lets the same bisection argument work in every degree.

* [Geometry.le_cubicrel_third and le_cubicrel_fourth](QINilpotent/PaperI/RelatorGrowth/Theorem.lean) prove le:cubicrel, using the outer reading above and the intrinsic comparison. For the fourth layer the premise is the third-layer inclusion on all cubics, obtained once the first half of th:detect is known. The [uniform estimate](QINilpotent/PaperI/RelatorGrowth/Bound.lean) applies whenever the cubic logarithm has norm at most the cube of the radius. The three output powers are exactly \(3i/(j+1)\) for \(i=1,2,j\), including polynomial dependence on \(p\).

* [Geometry.on_nets](QINilpotent/PaperI/NetTail/Theorem.lean) obtains a stretched exponential estimate from the moment bounds and nets of polynomial cardinality. The exponent is uniform in the number of segments. [Likely.diagonal](QINilpotent/PaperI/NetTail/Diagonal.lean) gives growing complexity and measurable good sets, without requiring the supremum of the tests to be measurable.

* [Geometry.net_on](QINilpotent/PaperI/NetCover/Theorem.lean) reduces the covering condition to polynomial coordinate bounds and an inverse polynomial mesh giving unit output precision. The [volume argument](QINilpotent/PaperI/NetCover/Separated.lean) works in arbitrary finite-dimensional parameter spaces. The centres lie inside the constraints, and the radius is included as one of the parameters.

* [Geometry.curve_compare](QINilpotent/PaperI/NetCurve/Compare.lean) bounds the discrepancy between two based unit-speed lifts by \(C(N\varepsilon+N^{-1})\) when the first paths are within \(\varepsilon\) on the unit interval. The [local computation](QINilpotent/PaperI/NetCurve/Step.lean) applies the quadratic vertical estimate to the right quotient of two left increments.

* [Geometry.Controlled](QINilpotent/PaperI/NetModulus/Control.lean) describes uniform families with polynomial growth and an inverse polynomial modulus of continuity. [Polynomial maps](QINilpotent/PaperI/NetModulus/Polynomial.lean) satisfy both requirements. [Controlled.net](QINilpotent/PaperI/NetModulus/Nets.lean) converts this into the required covering condition.

* [Geometry.controlled_arc](QINilpotent/PaperI/NetLift/Theorem.lean) transfers the inverse polynomial modulus from segment projections to lifted endpoints. Normalising a polynomial speed bound gives the unit-speed case. Undoing this dilation costs only a polynomial factor in exponential coordinates.

* [Geometry.UniformFirst](QINilpotent/PaperI/NetBases/Regular.lean) is the uniform relative logarithm estimate on the ordinary first projections. It implies a [uniform Lipschitz bound](QINilpotent/PaperI/NetBases/Uniform.lean) on translated free words. [Rebasing](QINilpotent/PaperI/NetBases/First.lean) agrees with shifting the original map on the whole group, almost surely for each fixed base. The covering argument can therefore use deterministic rebasing and needs no uncountable intersection of full-measure events.

* [Geometry.UniformFirst.travel_control](QINilpotent/PaperI/NetWords/Theorem.lean) gives polynomial bounds and a simultaneous modulus of continuity for the lifted logarithm in all parameters, for each fixed number of segments. [Padding](QINilpotent/PaperI/NetWords/Padding.lean) includes shorter words in the same parameter space.

* [Geometry.test_likely](QINilpotent/PaperI/NetTests/Theorem.lean) applies the covering argument to the difference of two linear readings. [Equal endpoints](QINilpotent/PaperI/NetTests/Equal.lean) remove the attained terms by cancellation. [Cubic endpoints](QINilpotent/PaperI/NetTests/Relation.lean) use le:cubicrel instead. Both estimates hold for the actual words with arbitrary changes of base in the indicated ranges.

* [Geometry.le_nets](QINilpotent/PaperI/NetReadings/Theorem.lean) gives all three tests in actual word coordinates. [PathTests](QINilpotent/PaperI/NetReadings/Fields.lean) uses the operator norm for the action component. The word length allowance is \(r^{1+\kappa}\), the output savings are \(\varepsilon/2\), and the base logarithm ranges over a ball of radius \(H_0^{n(H_0)+4}\). Relators are tested at the resulting endpoints.

* [GoodSets.weighted](QINilpotent/PaperI/NetRange/Theorem.lean) completes the precise ranges in le:nets. [Compact powers](QINilpotent/PaperI/NetRange/Base.lean) include the images of the intrinsic balls. All [weighted words](QINilpotent/PaperI/NetRange/Count.lean) of a common size tending to infinity fit in the length allowance. The assumed free action on generators suffices to preserve equal endpoints and [cubic relations](QINilpotent/PaperI/NetRange/Relator.lean), with the weight restriction only for \(t>1\). This estimate uses the path and relator comparisons, the regularity of the first projections and the lifting property of the free group. See [the application to boxes](QINilpotent/PaperI/BoxNets/Theorem.lean) in §8.

* [GoodSets.liftcone](QINilpotent/PaperI/NetLimits/Theorem.lean) connects le:nets to le:liftcone for the original maps. [Passing to limits](QINilpotent/PaperI/NetLimits/Limits.lean) yields the equal-endpoint and cubic tests. The components outside the target subspace [vanish](QINilpotent/PaperI/NetLimits/Off.lean). [Rebasing](QINilpotent/PaperI/NetLimits/Rebase.lean) preserves the word quasi-isometry constants exactly. The conclusion now requires the marking on generators, uniform quasi-isometries and regular first coordinates, a suitable extension and the good sets, with no additional limiting hypotheses on the paths beyond convergence of the rescaled first coordinates.

### §8, passage to the cone

* [Input 8.1](QINilpotent/PaperI/Cones/Input.lean) follows in the stratified exponential-coordinate model from FirstProof.affinity and Statements.intro_translation. The first block at the chosen point and every other Pansu block belong to the full group. This supplies differential invariance for the translation comparison. The leaf hypothesis uses the restricted metric as in Paper II §2.
* [The least invariant displacement space](QINilpotent/PaperI/Cones/Displacement.lean) \(P_0\) is the intersection of all invariant subspaces containing the displacements. With \(C=0\), `stable_displacement` proves \(\mathcal T(P_0,U,D)=0\) for \(D=D_{P_0}^0\) by applying Input 8.1(2) to \(D\). No affinity theorem is required for this step.
* [The leaf quotient](QINilpotent/PaperI/Cones/Leaf.lean) has zero first kernel. Input 8.1(1) applies directly in every rank, including equality with the ambient rank. Then `displacement_triple` proves \(\mathcal T(P_0,U,P_0)=0\) by applying Input 8.1(2) again.
* [Removal of C](QINilpotent/Common/RemoveCommon.lean) gives the descended tensor on \(V/C\) with zero common kernel and first kernel pulling back to \(S\). [Geometric descent](QINilpotent/PaperII/Carnot/CommonQuotient.lean) carries the map and the chosen block to the quotient. [Cones.errors_triple](QINilpotent/PaperI/Cones/Quotient.lean) pulls the last tensor identity back to the span of the original displacements for arbitrary \(C\). 
* [The contact equations](QINilpotent/PaperI/ConeContact/Linear.lean) hold on every horizontal line after normalisation. The common kernel is allowed to be non-zero. [Powers](QINilpotent/PaperI/ConePowers/Block.lean) derive the requisite pure powers from the word identities in Paper II. [The least weight](QINilpotent/PaperI/ConeWeights/Top.lean) is excluded by a prelimit equality test on its complementary pair.
* [Normal periods](QINilpotent/PaperI/ConeLines/First.lean) follow by moving smooth tests along parallel lines and blowing them down. [Propagation](QINilpotent/PaperI/ConeIncrements/Propagate.lean) passes these periods to the second and third coordinates. [The commutator reading](QINilpotent/PaperI/ConeContact/Freeze.lean) then vanishes.
* [Cones.le_qual](QINilpotent/PaperI/ConeContact/Conclusion.lean) gives both assertions for any frame constructed in §6 and any attained Pansu block. The factorisation is a function on the group quotient with values in the quotient of the horizontal layer by the common kernel.

* [IsBlock](QINilpotent/PaperI/BoxWeights/Block.lean) describes the admissible approximants for pr:boxes. [Projection off the common kernel](QINilpotent/PaperI/BoxWeights/Common.lean) keeps the weights and realises the quotient in the original horizontal layer. [FlagIso.piece_kernel](QINilpotent/PaperI/BoxWeights/Iso.lean) gives invertibility modulo the common kernel on a single diagonal block. [Interpolation](QINilpotent/PaperI/BoxWeights/Error.lean) recovers the admissible approximant from its values on the chosen generators with uniformly bounded loss, as recorded in [REPAIRS.md](REPAIRS.md).

* [Gap.linear](QINilpotent/PaperI/BoxGap/Upper.lean) bounds the off-diagonal error of the conjugated block by the inverse gap power. [Model.displacement](QINilpotent/PaperI/BoxGap/Model.lean) gives exactly \(t^{-1/2}\) on the remaining displacement. [model_bound](QINilpotent/PaperI/BoxGap/Uniform.lean) is uniform on the chosen compact box over all based limits of the prescribed Lipschitz bound.
* [uniform_models](QINilpotent/PaperI/BoxModel/Theorem.lean) applies le:qual to the lifted maps furnished by le:liftcone. [Coset equality](QINilpotent/PaperI/BoxModel/Cosets.lean) follows by checking each letter on the quotient retaining just half-weight generators. [Model.matching](QINilpotent/PaperI/BoxGap/Line.lean) identifies the matching component on homogeneous generator lines, including the space of weight one.

* [Family.fixed](QINilpotent/PaperI/BoxFamily/Fixed.lean) transfers the fixed aspect ratio estimate to the original scales once their ordinary limits have the models above. [Moving points](QINilpotent/PaperI/BoxFamily/Aspect.lean) allow the witness of failure to depend on the block chosen from the ordinary limit. The threshold may depend on the ratio, and the bound is uniform in it.

* [GoodSets.fixed](QINilpotent/PaperI/BoxSamples/Theorem.lean) gives (fixedt) on the good sets. In addition to any prescribed base in the indicated ball it allows an independent free centre at distance at most \(H_0^4\). [Polynomial bounds](QINilpotent/PaperI/BoxSamples/Base.lean) include the combined base in the original range of le:nets.

* [box_exists](QINilpotent/PaperI/BoxDomain/Exists.lean) gives compact neighbourhoods invariant under all contractions acting by scalars on the weight spaces. They may contain any prescribed compact set. [Family.increment](QINilpotent/PaperI/BoxDomain/Increment.lean) is the exact identity for a change of centre and side lengths. [Box.doubling](QINilpotent/PaperI/BoxDomain/Doubling.lean) compares errors at \((r,t)\) and \((2r,t/2)\), with a fixed factor for the interpolated approximant.

* [Box.records](QINilpotent/PaperI/BoxRecords/Theorem.lean) is the first-crossing construction in (records), using one sample at a time as in [REPAIRS.md](REPAIRS.md). [Record.error_small and Record.relative_large](QINilpotent/PaperI/BoxRecords/Limits.lean) give the two limiting assertions. [Earlier scales](QINilpotent/PaperI/BoxRecords/Prior.lean) allow any admissible radius and centre, and [the top estimate](QINilpotent/PaperI/BoxRecords/Top.lean) gives a uniform bound even when the centre allowance is doubled.

* [Record.block_limit](QINilpotent/PaperI/BoxDiagonal/Theorem.lean) gives convergence of the interpolating blocks at moving vectors. At [the matching radius](QINilpotent/PaperI/BoxDiagonal/Radius.lean) each weight uses a possibly different ordinary limit. [Stacking](QINilpotent/PaperI/BoxDiagonal/Iso.lean) the diagonal blocks of the resulting flag automorphisms gives an automorphism of the entire horizontal space preserving the common kernel, whose projection is the limiting block.

* [Record.approximation](QINilpotent/PaperI/BoxBalls/Approximation.lean) transfers the error to an ordinary ball at any shifted centre. [BallFit.compare](QINilpotent/PaperI/BoxBalls/Cancel.lean) cancels the approximating linear term on two dilates of the same point. [Box.growth](QINilpotent/PaperI/BoxBalls/Growth.lean) gives a uniform bound of order 32^j on balls of radius ρ 8^j through the record index, hence [an eventual uniform bound on each fixed ball](QINilpotent/PaperI/BoxBalls/Local.lean).

* [Box.holder](QINilpotent/PaperI/BoxInward/Holder.lean) gives an eventual uniform Hölder bound of exponent 2/3 on each ordinary ball. The [inward step](QINilpotent/PaperI/BoxInward/Positive.lean) uses fixed relative radius 1/32 and aspect 1/2. [Below the last index](QINilpotent/PaperI/BoxInward/Below.lean) the original Lipschitz bound supplies the same linear approximation estimate. [One induction](QINilpotent/PaperI/BoxInward/Steps.lean) therefore works at every scale.

* [Record.Limits](QINilpotent/PaperI/BoxVariation/Pointwise.lean) exists along each cofinal ultrafilter. The [limit is continuous at moving points](QINilpotent/PaperI/BoxVariation/Moving.lean), [non-zero with subquadratic growth](QINilpotent/PaperI/BoxVariation/Witness.lean), [normalised](QINilpotent/PaperI/BoxVariation/Normalisation.lean) and [invariant in higher outputs along lower letters](QINilpotent/PaperI/BoxVariation/Triangular.lean). If it is linear, [all its columns are strictly weight-decreasing](QINilpotent/PaperI/BoxVariation/Linear.lean).

* [Record.Limits.obstruction](QINilpotent/PaperI/BoxCubic/Obstruction.lean) finishes the algebraic contradiction given linearity and the derivative tests strictly above total weight two. [Changing each input by the inverse block](QINilpotent/PaperI/BoxCubic/Change.lean) eliminates the need for the separate kernel test at weight two. [The flag argument](QINilpotent/PaperI/BoxCubic/Flag.lean) applies to the variation composed on the right with that inverse.

* [BoxSystem.bound](QINilpotent/PaperI/BoxSymbol/Bound.lean) gives a finite bound on the lengths of non-vanishing words in the augmented contact system. At a character each real reading of the first component belongs to [the top layer](QINilpotent/PaperI/BoxSymbol/Top.lean) and then to [the common kernel](QINilpotent/PaperI/BoxSymbol/Common.lean). The projection row kills the latter. The two additional rows are homogeneous of degrees two and three.

* [Record.Limits.linear](QINilpotent/PaperI/BoxPolynomial/Theorem.lean) proves linearity from the continuous second and third variations satisfying the two line equations. [A change of horizontal frame](QINilpotent/PaperI/BoxWeak/Basis.lean) gives exactly the augmented system on test functions. Paper II's polynomial theorem applies to each scalar reading. The [dilation expansion](QINilpotent/PaperI/BoxPolynomial/Split.lean) and [geometric bound](QINilpotent/PaperI/BoxPolynomial/Remainder.lean) leave only a linear form on abelianisation.

* [VariationLaw](QINilpotent/PaperI/VariationLaw/Third.lean) gives exact product formulae for the second and third readings divided by the perturbation parameter, in the fixed ambient group. [Bisection](QINilpotent/PaperI/VariationSewing/Theorem.lean) removes the individual Lipschitz constants. Both the [second](QINilpotent/PaperI/VariationSegment/Second.lean) and [third](QINilpotent/PaperI/VariationSegment/Third.lean) relative segment readings are uniformly of order 4/3.

* [First variations on words](QINilpotent/PaperI/VariationWords/Limits.lean) exist simultaneously in the free group. [Append a letter](QINilpotent/PaperI/VariationWords/Equations.lean) to obtain the two horizontal differential equations. [Uniqueness](QINilpotent/PaperI/VariationWords/Uniqueness.lean) uses only differentiation on real lines. In particular the horizontal variation and the limiting linear model determine both higher readings even before projection to the leading tensor.

* [Naturality of the word lift](QINilpotent/PaperI/VariationLinear/Naturality.lean) and [comparison with a linear family](QINilpotent/PaperI/VariationLinear/Compare.lean) give [the variation of a pure triple](QINilpotent/PaperI/VariationLinear/Theorem.lean). The model can move with the scale. The computation uses the exact logarithmic triple, so it remains valid above step three.

* [Projection at the box scale](QINilpotent/PaperI/VariationProjection/Scale.lean) is a linear map on the ambient free Lie algebra. [Its limit](QINilpotent/PaperI/VariationProjection/Limit.lean) realises the leading tensor and applies to moving arguments. No choice of coordinates on the varying quotients is required.

* [Descent](QINilpotent/PaperI/VariationDescent/Equal.lean) handles the left-translation correction by first proving independence of the second reading. The [projected equations](QINilpotent/PaperI/VariationDescent/Equations.lean) are the exact horizontal system for the leading tensor. [High-weight tests](QINilpotent/PaperI/VariationDescent/Infinitesimal.lean) then give the infinitesimal equations in the linear case. These conclusions assume the three limiting [path tests](QINilpotent/PaperI/VariationDescent/Tests.lean).

* [Continuity of the primitives](QINilpotent/PaperI/VariationContinuity/System.lean) follows by bounding derivatives along short polygons. [Record.impossible](QINilpotent/PaperI/BoxObstruction/Theorem.lean) completes the contradiction for a sequence passing the three limiting tests and satisfying the ordinary model hypothesis. The first crossings themselves furnish the required motion.

* [Undoing both substitutions](QINilpotent/PaperI/BoxReadings/Undo.lean) gives exact identities between the projected and ordinary path readings. The action component has an extra moving test direction costing \(O(r\sqrt t)\). The third-layer denominator includes \(\sqrt t\). Thus [the three tests](QINilpotent/PaperI/BoxReadings/Theorem.lean) follow from their original bounds with any saving \(\alpha>\kappa\sigma\).

* [GoodSets.pr_boxes](QINilpotent/PaperI/BoxNets/Theorem.lean) proves pr:boxes for any fixed compact set in the free group. The first projection of the rebased map is scaled on both sides and represented in the fixed complement of the common kernel. The prescribed base can be anywhere in the compact powers of length at most \(H_0^4\). The error bound holds for every admissible dyadic aspect ratio and \(0<\sigma\le d\), provided \(\kappa\le 1/5\) and \(\kappa\sigma<\varepsilon/2\). The [three path tests](QINilpotent/PaperI/BoxNets/Samples.lean) are proved from the original good sets. [Faithfulness](QINilpotent/PaperI/BoxNets/Extension.lean) compares the original and extended third readings. The result uses the marking, regularity, uniform quasi-isometries, a substitution action for the free source, the extension and the estimates of le:nets, as required in the geometric argument. The following steps pass from these estimates to th:detect.

* [LeastChord](QINilpotent/PaperI/DetectScales/LeastChord.lean) extracts one non-zero scalar coordinate from a non-zero tensor. The inverse box map times the chord length is bounded in every weight, so one may test both ends of a half chord on a fixed compact set in any direction. The two evaluations cancel the linear approximation. Reducing the resulting saving to at most the exponent of the exceptional probability gives an allowance linear in the moment order.
* [Impossible](QINilpotent/PaperI/DetectRays/Impossible.lean) rules out this family of scalar chord estimates for a stable ordinary image. The stationary corrections cost at most four times one endpoint norm. Summation from infinity uses qualitative sublinearity on inner rays. The square-root estimate and the principal-letter comparison transfer the gain to every ray above the stable space, and fixedness then forces the functional to vanish.
* [FreeModel](QINilpotent/PaperI/FreeModel/Substitution.lean) supplies the free stratified group and its substitutions. The dimension of a generated algebra is bounded by the dimensions of its spaces of bracket words. Maximise the dimension and use the graph in a product to obtain the universal property. This also covers zero generators.

* [Passing tests](QINilpotent/PaperI/FreePassing/Theorem.lean) and [the non-zero chord](QINilpotent/PaperI/FreePassing/Chord.lean) specialise the estimates of §7 to the free group and its cubic extension. The [graded identification](QINilpotent/PaperI/DetectMark/Identify.lean) of the original map is obtained by undoing both stationary gauge endpoints in the scaling limit. [Lift](QINilpotent/PaperI/DetectMark/Lift.lean) constructs the required marked homomorphism into the stable subgroup. [Factor](QINilpotent/PaperI/DetectMark/Factor.lean) gives the ordinary factorisation for the third piece.
* [Geometry.th_detect_third](QINilpotent/PaperI/DetectMark/Third.lean) and [Geometry.th_detect_fourth](QINilpotent/PaperI/DetectMark/Fourth.lean) prove th:detect in both degrees in the marked exponential-coordinate model. The latter uses precisely the common-kernel inclusion and power assumption of the manuscript. Both are proved from the original uniform first-coordinate bound, compact moment control, normalisation and uniform word quasi-isometry, with the marked gauge and polynomial moments. There is no assumption of passing tests, a chosen limiting identification, or a box estimate in either statement.

### §9, the ordered Hessian and powers


* [Slow stages](QINilpotent/PaperI/PowerSlow/Stage.lean) gives \(V_2\subseteq C_3\) and vanishing on \(V\times V_1\times V_1\) from co:beta and th:detect. [The remaining order](QINilpotent/PaperI/PowerSlow/Rows.lean) follows from a strict power gain for the mixed rows.
* [The fresh factor](QINilpotent/PaperI/HessianVelocity/Fresh.lean) has velocity \(\mathrm{Ad}(\exp s)Z-\mathrm{dexp}(-s)u\) at zero. [Expansion](QINilpotent/PaperI/HessianVelocity/Expansion.lean) retains brackets through weight three in the chosen reading. This only uses a scalar functional killing the fourth ideal.
* [Concatenation](QINilpotent/PaperI/HessianLog/Actual.lean) proves eq:rebase for the logarithmic comparison. [The two equations](QINilpotent/PaperI/HessianMoment/Equations.lean) and [the derivative of the principal part](QINilpotent/PaperI/HessianMoment/Ordered.lean) hold in all finite moments for any passage with velocity in the ideal. In eq:hessian the reference marking belongs to the last slot of the area. The remaining term is to be differentiated weakly. [The cubic error](QINilpotent/PaperI/HessianRows/Increment.lean) has the algebraic increment formula in eq:Einc.

* [Moment continuity](QINilpotent/PaperI/HessianContinuity/Log.lean) follows from the velocities by a local exponential frame and the cocycle rule. [Physical equations](QINilpotent/PaperI/HessianList/Theorem.lean) assemble the first, second and third derivatives at each starting point. [Powers.hessian](QINilpotent/PaperI/HessianUnit/Theorem.lean) proves eq:hessian on unit tests at any two letter lengths.
* [The cubic term](QINilpotent/PaperI/HessianSlow/Split.lean) uses just the primitive \(T(f,f,Of)/3\), where \(O\) represents reduction modulo \(V_1\). The identity \(T(f,f,v)-T(f,f,Ov)=T(f,Of,v-Ov)\) keeps a gained undifferentiated factor after the product rule. [The middle term](QINilpotent/PaperI/HessianSlow/Mixed.lean) uses \(T(f,f,y)\) in the same way. [Pure squares](QINilpotent/PaperI/HessianSlow/Squares.lean) and [Slow.row_high](QINilpotent/PaperI/HessianSlow/Theorem.lean) give the mixed row at height \(1-3\epsilon/2\) by the character criterion, conditional on the three input box bounds and the comparison equations.

* [Compact boxes](QINilpotent/PaperI/PowerTravel/Compact.lean) have bounded length in the unit segments on the listed axes. [Flow bounds](QINilpotent/PaperI/PowerTravel/Rays.lean) therefore suffice for every box. [PowerMark](QINilpotent/PaperI/PowerMark/Theorem.lean) realises the system on every spanning list with compatible reference lifts. Its velocities are centred against exactly the fixed vectors of the pulled back action. [PowerList](QINilpotent/PaperI/PowerList/Margin.lean) verifies the two strict quotient bounds and the raw one from the residual construction.
* [PowerReturn](QINilpotent/PaperI/PowerReturn/Gain.lean) uses the positive-height [return theorem](QINilpotent/PaperI/ReturnWindow/Power.lean). The short marking read in the tensor and the short direction on which the power improves may be distinct. Append both to an arbitrary spanning list. [Whole-subgroup gain](QINilpotent/PaperI/PowerReturn/Whole.lean) and [separation by scalar functionals](QINilpotent/PaperI/PowerReturn/Scalar.lean) yield [Powers.le_twoslow](QINilpotent/PaperI/PowerReturn/Theorem.lean) with no remaining analytic premise. Its axiom inspection gives only the three standard Lean dependencies.

* For th:powers, [Marks.injective](QINilpotent/PaperI/PowerSymbol/Injective.lean) proves the complex character test for the limiting Hessian. The [projection](QINilpotent/PaperI/PowerSymbol/Common.lean) removes the common kernel in the weight-one layer. [Marks.solve](QINilpotent/PaperI/PowerSymbol/Solve.lean) gives the fixed estimate. [The split into weights](QINilpotent/PaperI/PowerWeights/Split.lean) and [finite descent](QINilpotent/PaperI/EstimatePerturb/Theorem.lean) give [Marks.close](QINilpotent/PaperI/PowerWeights/Closure.lean) at all positive interpolation parameters from eq:joint, the half-letter equations and an initial bound on the horizontal readings.

* [Term estimates](QINilpotent/PaperI/PowerCosts/Linear.lean) and [the joint equations](QINilpotent/PaperI/PowerExpansion/Theorem.lean) realise the hypotheses of the character estimate. [Finite continuation](QINilpotent/PaperI/PowerContinuation/Endpoint.lean) reaches the endpoint directly. The [adapted list](QINilpotent/PaperI/PowerAdapted) includes a direction chosen after the exponent, as needed to pass back to a subgroup. [Powers.th_powers and Powers.th_powers_squares](QINilpotent/PaperI/PowerPhysical/Theorem.lean) prove the power estimates and the common windows. [Powers.fourth_vanishing](QINilpotent/PaperI/PowerPhysical/Fourth.lean) now discharges the extra hypothesis of th:detect. These three theorems use only the standard Lean dependencies.


### §§10–13, the scalar tensor

* [Free trials](QINilpotent/PaperI/LoopList/Free.lean) permit arbitrary inner lists. [Trace rows](QINilpotent/PaperI/TraceRows/Result.lean) and [the commuting family](QINilpotent/PaperI/TransportMetric/Theorem.lean) provide algebraic parts of §§11–12. [The diagonal conclusion](QINilpotent/PaperI/OrderedPhysical/Scalar.lean) uses the adapted frame, the row estimates, the algebraic reduction and the primitive exclusion. [Upper.scalar_of_least](QINilpotent/PaperI/UpperAssembly/Theorem.lean) now supplies those inputs from the geometric and stationary data of the marked least realisation and the published heat theorem.

* [Loops.kappa](QINilpotent/PaperI/LoopKappa/Theorem.lean) gives le:kappa for every derived letter. A bound on the scalar reader with exponent \(w\in[0,1/2]\) yields every exponent strictly above \(1-t_i/2+w/2\) for the corresponding second coordinate. The proof uses the §9 group powers and a second marking.

* [Transport.le_short](QINilpotent/PaperI/TransportShort/Theorem.lean) proves le:short, including conditional area, conditional curl and the use of minimality for a realising change. In particular the primitive exclusion here is derived for the whole subspace stated in the lemma. [Ordered.hidden_powers](QINilpotent/PaperI/OrderedHidden/Theorem.lean) gives eq:hiddenpowers using the scalar diagonalisation and the preceding estimates.

* [Loops.loop_bound](QINilpotent/PaperI/LoopComparison/Theorem.lean) is the infimum comparison in le:loop. It uses the relative word bound at each auxiliary length. [The commuting case](QINilpotent/PaperI/LoopWord/Commuting.lean) allows the factor \(2\). [Loops.strict](QINilpotent/PaperI/LoopStrict/Theorem.lean) proves both comparisons and both strict bounds of co:strict. The main chain can use an ambient class bound. [Loops.loop_inner and strict_inner](QINilpotent/PaperI/AuditLoop/Theorem.lean) give the exact ratio \(c/(c-1)\) with the intrinsic class \(c\) of the inner group. [The power infima](QINilpotent/PaperI/AuditLoop/Kappa.lean) need not be attained.

* [Transport.Short.traces and Transport.pr_positive](QINilpotent/PaperI/TransportPairs/Trace.lean) give the vanishing, reduction and definite form from le:short and the §11 trace estimates. [Ordered.th_diag](QINilpotent/PaperI/OrderedPhysical/Scalar.lean) gives th:diag and the equality of the radical and first kernel under the stated local inputs. These are local results. The final assembly below supplies the trace and transport hypotheses.

* [Transport.transport_of_trace](QINilpotent/PaperI/TransportMarked/Theorem.lean) combines the least realisation, th:powers and co:strict with the trace estimate to give the §12 conclusions. For le:equal see [the equations](QINilpotent/PaperI/TransportEqual/System.lean), [complex exclusion](QINilpotent/PaperI/TransportEqual/Complex.lean) and [the infima](QINilpotent/PaperI/TransportInner/Infima.lean). [The commuting family and ambient action](QINilpotent/PaperI/TransportInner/Commute.lean) give pr:commute.

* [Upper.scalar_results](QINilpotent/PaperI/UpperScalar/Theorem.lean) connects the transport conclusion directly to th:diag, the hidden powers and all the scalar inputs of §15. The new diagonal basis may have a different definite direction. The sum of squares proves definiteness on that direction and the exclusion in §12 applies to every such direction.

* [Traces.pr_trace](QINilpotent/PaperI/TraceZero/Theorem.lean) gives pr:trace. The heat equation is applied on the free list with a clock of weight two, allowing the marking of the clock to vanish. See [the positive gain](QINilpotent/PaperI/TracePositive/Theorem.lean), [the closing estimate](QINilpotent/PaperI/TraceCloser/Theorem.lean) and [the zero gain case](QINilpotent/PaperI/TraceZero/Equation.lean). [Traces.trace_bounds](QINilpotent/PaperI/TraceZero/Transport.lean) supplies the §12 input simultaneously for the required rows. Both statements use [Energy.trace_on_list](QINilpotent/PaperI/EstimateEnergy/Potentials.lean) via [Traces.inversion](QINilpotent/PaperI/TraceHeat/Inversion.lean).

### §14, the class of the discrepancy ideal

* [The scalar pairing condition](QINilpotent/PaperI/ClassPairs/Separation.lean) is [equivalent](QINilpotent/PaperI/ClassPairs/Section.lean) to the formulation of pr:pair with an arbitrary second section. [Discrepancy.class_of_pair](QINilpotent/PaperI/ClassPairs/Theorem.lean) proves th:class from that proposition. This is a local implication. It has no additional premise on the fourth component, and the proof uses only the three standard Lean dependencies. The proof of the proposition is given below.


* [The free comparison](QINilpotent/PaperI/UpperList/Free.lean) takes the first lifts as reference, without a spanning assumption. [The passive error terms](QINilpotent/PaperI/UpperTerms/Equation.lean) fit at any height above \(11/6\) for which the full alternating area has the required estimate. [Upper.altpassive](QINilpotent/PaperI/UpperTwo/Theorem.lean) uses two letters, of lengths \(1,q\) with \(8/9<q<1\). It proves eq:altpassive by returning the two ordered readings on opposite letters. [Upper.isotropic](QINilpotent/PaperI/UpperTwo/Isotropic.lean) proves both clauses of eq:isotropic under the contradiction hypothesis on the stable space, using the scalar diagonalisation and its powers. The proof uses only the three standard Lean dependencies.

* [Upper.select](QINilpotent/PaperI/UpperAxes/Choice.lean) chooses the clock and the two families of auxiliary directions. [The projection identity](QINilpotent/PaperI/UpperAxes/Readings.lean) uses full auxiliary readings. Its two residual terms are pairings with the radical of the form on the common kernel.

* [Upper.Plan.area](QINilpotent/PaperI/UpperArea/Theorem.lean) estimates the full alternating area using both orders of the residual product. [Initial.minimum](QINilpotent/PaperI/UpperLengths/Minimum.lean) proves feasibility and existence of a least real parameter from the physical bounds. [Integral weights](QINilpotent/PaperI/UpperLengths/Rational.lean) for rational lengths realise the prescribed spatial and temporal degrees.

* [The choice of two trial heights](QINilpotent/PaperI/UpperTrial/Theorem.lean) reduces the contradiction to a uniform improvement on a rational list. [Physical lifts](QINilpotent/PaperI/UpperInitial/Theorem.lean) provide the starting bounds. [Pullback](QINilpotent/PaperI/UpperReturn/Pullback.lean) preserves the prices and primitive exclusion. [Ordered readings](QINilpotent/PaperI/UpperOrdered/Theorem.lean) and [their return](QINilpotent/PaperI/UpperReturn/Theorem.lean) give that improvement once the third potential is controlled at the trial height. [Trial.mixed](QINilpotent/PaperI/UpperMixed/Theorem.lean) proves this in the first case of the clock choice, with only the standard Lean dependencies.

* [IntegralList.invert](QINilpotent/PaperI/UpperInversion/Theorem.lean) treats the second choice of the clock. [Trial.slopes](QINilpotent/PaperI/UpperPreliminary/Theorem.lean) constructs the list-invariant coefficients. [Slopes.difference](QINilpotent/PaperI/UpperCorrection/Difference.lean) subtracts the drift on the right interval. [Slopes.estimate](QINilpotent/PaperI/UpperCorrection/Estimate.lean) applies replacement also at the bottom height. [Trial.drift_time](QINilpotent/PaperI/UpperHeat/Time.lean) and [Trial.improvement](QINilpotent/PaperI/UpperHeat/Theorem.lean) complete the analytic argument.

* [Upper.pr_pair](QINilpotent/PaperI/UpperPair/Theorem.lean) proves the pairing proposition for any first section of the least realised ideal. [Upper.th_class](QINilpotent/PaperI/UpperPair/Class.lean) gives the span, centrality in the ambient algebra and \(N_4=0\). The [direct estimate with drift](QINilpotent/PaperI/UpperInversion/Theorem.lean) supplies the analytic step in both proofs. The Lean axiom report for both contains only the three standard dependencies.

### §15, the common kernel

* [Kernels.th_common](QINilpotent/PaperI/KernelJoint/Theorem.lean) proves the equality for every functional of maximal rank, identifies the bracket kernel and proves both commutations. Its inputs include centrality and the scalar results. [Kernels.rectangle](QINilpotent/PaperI/KernelRectangle/Bound.lean) gives the derived-flow comparison of le:rectangle. [Kernels.final_inner](QINilpotent/PaperI/KernelRectangle/Theorem.lean) gives the row bound and the simultaneous infima \(1/3,1/5\). No power at the infimum is inferred.

* [OneThird.common_of_least](QINilpotent/PaperI/MaximalJoint/Common.lean) and [OneThird.inside_of_least](QINilpotent/PaperI/MaximalJoint/Inside.lean) derive the common kernel, both commutations, the diagonal form, the passive estimates and the inner powers from a least realisation.

### §16, the one-third bound

* [Exterior.row_kernel](QINilpotent/PaperI/ExteriorRow/Theorem.lean) gives le:rowkernel, including equality of the two infima and the improved infima on the intersection. [The shear](QINilpotent/PaperI/ExteriorShear/Action.lean) and [the measurement](QINilpotent/PaperI/ExteriorSelect/Measuring.lean) supply the algebraic data for the exterior directions.

* [The bottom marking](QINilpotent/PaperI/ExteriorSelect/Kernel.lean), [the three ambient weak equations](QINilpotent/PaperI/ExteriorSystem/Terminal.lean), [their pullback](QINilpotent/PaperI/ExteriorWeak/Pull.lean) and [the exterior descent](QINilpotent/PaperI/ExteriorChain/Relation.lean) supply the initial part of the proof of th:third.

* [Exterior.critical_area](QINilpotent/PaperI/AreaCurl/Physical.lean) and [Exterior.thirdY](QINilpotent/PaperI/AreaLong/Theorem.lean) give the remaining estimate on the long list. [The other coordinate](QINilpotent/PaperI/ExteriorEndpoint/FromLong.lean) uses exact finite descent below weight three and the homogeneous character at equality. [Exterior.third_windows](QINilpotent/PaperI/ExteriorEndpoint/Theorem.lean) gives the ambient square windows, [OneThird.windows_of_least](QINilpotent/PaperI/MaximalJoint/Windows.lean) supplies them simultaneously for each maximal measurement, and [OneThird.th_third_rows](QINilpotent/PaperI/JointCycle/Rows.lean) gives the summable bound with its moment dependence and little-oh growth. Together these prove th:third.

### The fourth moment action

* [Spatial.fourthAction](QINilpotent/PaperI/SpatialFourth/Action.lean) supplies the strongly continuous action required for the fourth-moment estimates of §17. It is induced by the same shifts as the given Hilbert action. Continuity on bounded vectors follows by interpolation. Isometry and density give continuity on all of \(L^4\).

### §17, construction of the correction

* [The graph calculation](QINilpotent/PaperI/LiftGraph/Square.lean) gives the square of the covariant derivative by commuting derivatives on smooth tests. [The product identity](QINilpotent/PaperI/LiftGraph/Product.lean) uses the graph extension with one weakly differentiable factor. [Orthogonality](QINilpotent/PaperI/LiftGraph/Orthogonal.lean) shortens the proof as recorded in [REPAIRS.md](REPAIRS.md).
* [The lifted primitive](QINilpotent/PaperI/LiftCut/Fields.lean) gives eq:cutK and eq:cutK2 with any fixed section. [MC.cuteq](QINilpotent/PaperI/LiftCut/Exact.lean) proves eq:cuteq in the exact form \(d_{J,0}K_j=\mathbb E Q(P_j\xi)-\Omega_j\), with no asymptotic remainder at this stage. [The central error](QINilpotent/PaperI/LiftCut/Error.lean) is the pairing with the actual quadratic fluctuation.

* [Cycle correction](QINilpotent/PaperI/Correction.lean) constructs a fixed splitting of the boundary, allowing the error to be tested on cycles. [Chains](QINilpotent/PaperI/LiftMain/Cycle.lean) are finite real sums of pairs, with boundary given by the bracket. [Adjustment](QINilpotent/PaperI/LiftMain/Adjust.lean) constructs the central term. [MC.both_limits](QINilpotent/PaperI/LiftMain/Limits.lean) proves the two limits under the cycle condition.
* [Common limit](QINilpotent/PaperI/CommonLimit.lean) proves existence and extension of the ordinary scalar limit, its finite-dimensional version via the double dual, and simultaneous linear constraints. Extending to all sequences is harmless here because the given functional on the prescribed domain is preserved.
* [Generation](QINilpotent/PaperI/Generation.lean) proves surjectivity from surjectivity modulo the commutator ideal by lower central induction. Mathlib's term zero corresponds to the manuscript's first term.
* [End of §17](QINilpotent/PaperI/MarkedLift.lean), theorem markedLift_of_limits, constructs a Lie equivalence preserving both markings from the two limits for the corrected sequence. It assumes equal dimensions, surjectivity on the first quotient, an abelian correction space inside the derived algebra, the fixed extension on the prescribed sequences and the two scalar-tested limits. [Change.marked_of_cycles](QINilpotent/PaperI/LiftMain/Conclusion.lean) applies this to the actual correction. Apart from the stationary and geometric inputs described in §2, the remaining hypotheses are centrality of \(N_3\) and vanishing of the central error on cycles. The former follows from [th:class](QINilpotent/PaperI/UpperPair/Class.lean) and the latter from [the simultaneous windows](QINilpotent/PaperI/JointCycle/Theorem.lean) below.

* [Scalar normal coordinates](QINilpotent/PaperI/CycleNormal/Diagonal.lean) encode the conclusion of th:diag on an individual row. Given those coordinates, centrality and annihilation by the regular rows, [Jacobi](QINilpotent/PaperI/CycleNormal/Shear.lean) gives the shear. [Projection](QINilpotent/PaperI/CycleNormal/Equations.lean) proves eq:shear and the ordinary derivative formula for the primitive. [Contraction](QINilpotent/PaperI/CycleNormal/Wedge.lean) evaluates the central error on any finite sum of pairs. [Detection](QINilpotent/PaperI/CycleNormal/Detection.lean) needs only a family separating points of the third term.
* [The fourth-moment action](QINilpotent/PaperI/CycleFour/Action.lean) uses multiplication \(L^4\times L^4\to L^2\). [Density in the first derivative graph](QINilpotent/PaperI/CycleFour/Extend.lean) follows by convolution and the closed graph theorem. [Integration by parts](QINilpotent/PaperI/CycleParts/Identity.lean) proves eq:cycleibp on the \(L^2\) graph, including its diagonal specialisation.
* [The summable error](QINilpotent/PaperI/CycleParts/Summable.lean) uses only the second and fourth moment estimates at the one-third exponent. [The exchange of limits](QINilpotent/PaperI/CycleParts/Exchange.lean) applies to differences of neighbouring scales. [Window estimates](QINilpotent/PaperI/CycleWindow/Limits.lean) prove the fixed-cut and uniform bounds. [MC.cycles_of_windows](QINilpotent/PaperI/CycleShear/Conclusion.lean) reduces cancellation on all cycles to the scalar diagonalisation and simultaneous [windows](QINilpotent/PaperI/CycleWindow/Window.lean) on finite sets of directions.
* [Finite frames](QINilpotent/PaperI/SmoothWord/Frame.lean) for words in exponential rays, [a compact kernel](QINilpotent/PaperI/SmoothWord/Weights.lean) and [the transfer identity](QINilpotent/PaperI/SmoothWord/Transfer.lean) give simultaneous smoothing on every scale. The [strong derivative](QINilpotent/PaperI/SmoothOrbit/Strong.lean) follows by integrating weak identities before differentiating in the fourth moment space. [ThirdGrowth.window](QINilpotent/PaperI/SmoothOrbit/Window.lean) uses just the [two dyadic estimates](QINilpotent/PaperI/SmoothOrbit/Growth.lean) of th:third on compact word balls.
* [Diagonal.le_cycle](QINilpotent/PaperI/SmoothCycle/Cycle.lean) proves le:cycle given those estimates on the row in question. [Change.marked_of_detection](QINilpotent/PaperI/SmoothCycle/Conclusion.lean) proves marked rigidity given centrality and a separating family of diagonal rows with these growth bounds, in the indicated stationary setting. The required diagonal forms follow from §§9–13. The [ambient windows](QINilpotent/PaperI/MaximalJoint/Windows.lean) supply the remaining growth bounds. The endpoint variant is described in [REPAIRS.md](REPAIRS.md).

* [Cocycle.Marked.of_windows](QINilpotent/PaperI/JointCycle/Theorem.lean) carries the simultaneous one-third windows for a least realisation, together with centrality, to the full marked conclusion. Both inputs are now supplied by OneThird.windows_of_least.

### §§1 and 17, the main conclusions

* [Cocycle.Marked.intro_ideal](QINilpotent/PaperI/MarkedConclusion/Ideal.lean) proves existence of the least attained ideal, centrality of its third term and vanishing of the fourth. [Cocycle.Marked.th_main](QINilpotent/PaperI/MarkedConclusion/Theorem.lean) proves marked rigidity for the stationary data with common word bounds, uniform first derivatives and moment control, for every common cut sequence, every allowed pair of layer projections and every common linear extension of the limit.
* [Cocycle.Rigidity.isomorphism](QINilpotent/PaperI/Classification/Forget.lean) selects one common extension and [Scaling.integrate](QINilpotent/PaperI/Classification/Graph.lean) exponentiates the graph. [Scaling.iso_of_word](QINilpotent/PaperI/Classification/Forward.lean) starts with a single based quasi-isometry. [Scaling.classification](QINilpotent/PaperI/Classification/Theorem.lean) proves both implications in global exponential coordinates, for arbitrary initial maps and left invariant distances satisfying subdivision. This includes [Riemannian distances](QINilpotent/PaperI/CoarseMetric/Riemannian.lean). [The converse](QINilpotent/PaperI/Classification/Reverse.lean) uses compactness of the unit ball. The proof uses the [direct estimates](HEAT-ESTIMATE.md). The group data are the exponential charts and central filtrations of the project.

* [Scaling.riemannian_hull](QINilpotent/PaperI/AuditModel/Theorem.lean) produces a smooth representative at bounded distance and an ergodic hull whose range is precisely the compact closure of its rebasing orbit. [RegularHull.marked_rigidity](QINilpotent/PaperI/AuditCuts/Theorem.lean) works with the prescribed orthogonal projections on scalar functions and one linear extension of the limit for every row of the integral. [RegularHull.least_discrepancy](QINilpotent/PaperI/AuditGauge/Theorem.lean) uses weak derivatives tested by integration by parts. The [classification](QINilpotent/PaperI/SimplyConnected/Classification.lean) starts with the simply connected Riemannian Lie groups themselves. [Main.nilpotence](QINilpotent/PaperI/SimplyConnected/Lie.lean) proves equivalence of the two nilpotence hypotheses under the manifold hypotheses.

* [Family.smooth_limits](QINilpotent/PaperI/HullClosure/Jets.lean#L156) identifies the pointwise topology on the compact hull with smooth convergence on compact sets. The proof uses the closed graph of all admissible local parameters. It yields joint continuity of the derivative of each order without choosing parameters continuously.
* [Main.regular_hull](QINilpotent/PaperI/TangentHull/Existence.lean) produces the smooth hull on the original simply connected groups. The [normalised exponential](QINilpotent/PaperI/TangentExp/Normalise.lean) has derivative one at the origin. [Velocity](QINilpotent/PaperI/TangentExp/Velocity.lean) identifies the derivatives on all rays with the ordinary manifold differential at the identity. [Main.marked_rigidity](QINilpotent/PaperI/TangentHull/Theorem.lean) and [Main.least_discrepancy](QINilpotent/PaperI/TangentHull/Ideal.lean) now quantify over [these smooth hulls](QINilpotent/PaperI/TangentHull/Data.lean), using the actual Lie brackets and lower central series on the tangent spaces. The [bilipschitz converse](QINilpotent/PaperI/AuditMetric/Theorem.lean) assumes continuity of the two Riemannian tensors, which is automatic in the smooth case.

* [Main.classification_on_groups](QINilpotent/PaperI/AuditHypotheses/Theorem.lean) constructs the distances on the two smooth Lie groups. The [comparison of distances](QINilpotent/PaperI/AuditHypotheses/Comparison.lean) applies to each map. [Main.marked_class_four](QINilpotent/PaperI/AuditMarked/Theorem.lean) gives the isomorphism modulo the fifth term, with both prescribed markings. It also proves uniqueness on each associated graded layer.

### §18, moving origins

* [PointwiseLimit.hull](QINilpotent/PaperI/MovingCone/Smoothed.lean) gives a compact family containing smooth representatives with the same limit. [Moving.fixedflag_hull](QINilpotent/PaperI/MovingSlope/Hull.lean) proves le:fixedflag for all basepoints and signed lengths, with one exponent for the entire flag.

* [Moving.le_ordered](QINilpotent/PaperI/MovingOrdered/Theorem.lean) proves le:ordered. The test averages are push-forwards of compactly supported smooth densities on the free group. The resolution into ergodic laws is constructed in Lean. In the mixed derivatives the individual characters disappear.

* [Moving.th_moving](QINilpotent/PaperI/MovingResult/Theorem.lean) gives th:moving and intro:moving for uniform word quasi-isometries, assuming only pointwise convergence to a graded isomorphism. Its companion theorem gives the full lift when the common kernel vanishes. [Moving.moving_law](QINilpotent/PaperI/MovingResult/Law.lean) proves the criterion using agreement of the ergodic components. The final linear algebra uses the [componentwise triangularity](QINilpotent/PaperI/MovingRaise/Inverse.lean) and [graded comparison](QINilpotent/PaperI/MovingLift/Graded.lean).

* [Moving.th_moving_metric](QINilpotent/PaperI/MovingResult/Metric.lean) handles metric quasi-isometries without a basing assumption. [PansuAt.lifts](QINilpotent/PaperI/MovingZoom/Theorem.lean) passes from any prescribed Pansu differential of a cone map along a nontrivial filter to the moving theorem using a sequence of finite tests.

* [Moving.moving_metric_law](QINilpotent/PaperI/AuditMoving/Theorem.lean) starts with the sequence of quasi-isometries, smooths it with uniform bounds and constructs a compact hull, the invariant local limit and its ergodic components.

* [Main.moving](QINilpotent/PaperI/TangentMoving/Theorem.lean) allows arbitrary source basepoints. [Main.common_iff](QINilpotent/PaperI/TangentMoving/Kernel.lean) reads the common kernel from the actual triple bracket modulo the fourth term. The [comparison of smoothings](QINilpotent/PaperI/MovingChange/Agreement.lean) tests each vector of a basis by the mean error of normalised dyadic increments. [Moving.moving_smoothing](QINilpotent/PaperI/MovingChange/Theorem.lean) and [Main.moving_agreement](QINilpotent/PaperI/MovingChange/Manifold.lean) give the full lift for a prescribed limiting law whenever the components agree on that kernel.

### §19, the examples

* [Examples.Engel.mixed](QINilpotent/PaperI/ExampleEngel/Theorem.lean) gives the example without ergodicity, with the polygonal distance estimates, the measures on the orbit closure, the graded automorphism and the obstruction to a lift. [The ergodic strip law](QINilpotent/PaperI/ThresholdStrips/Theorem.lean) and [the modified cuts](QINilpotent/PaperI/ThresholdCuts/Theorem.lean) have also been constructed. [Examples.Strips.Sample](QINilpotent/PaperI/ExampleStrips/Theorem.lean) supplies the strip examples for the entire range from zero to one sixth. The standard cuts give divergence below the endpoint and a nonzero shear at the endpoint. The modified cuts give the original second component identically.

* [Examples.Strips.strip_hulls](QINilpotent/PaperI/AuditAngular/Examples.lean) proves the all-sample bound of exponent \(1-a\) in §19 and supplies both the standard cuts and the prescribed nested modified cuts.

### §20, the threshold

* [Threshold.le_pairing](QINilpotent/PaperI/ThresholdPair/Theorem.lean) gives the common limit of the cut pairings and [the envelope criterion](QINilpotent/PaperI/ThresholdEnvelope/Theorem.lean) equates integrability with the geometric series test. [Angular cuts](QINilpotent/PaperI/ThresholdFlag/Common.lean), their [bounds](QINilpotent/PaperI/ThresholdFlag/Bounds.lean) and the [Heisenberg tests](QINilpotent/PaperI/ThresholdFlag/Heis.lean) have been constructed.

* [The upper bound](QINilpotent/PaperI/ThresholdPhysical/Regularise.lean) gives the common limit and the rate for a regular hull, with the original error bound. For the other direction, the [walk](QINilpotent/PaperI/ThresholdWalk/Theorem.lean) obeys the required envelope, and [the Heisenberg argument](QINilpotent/PaperI/ThresholdContact/Theorem.lean) turns two distinct limits into a primitive obstruction. [Examples.Pulse.counterexample](QINilpotent/PaperI/ExampleThreshold/Theorem.lean) completes th:threshold and intro:threshold. For any divergent envelope the same standard sequence of cuts realises all the central shears. Counterexample.full proves the least-ideal assertion and Counterexample.stable_zero proves vanishing of the stable space. [Joint measurability](QINilpotent/PaperI/ExampleRegular/Joint.lean) is checked for both families. [Law.moments](QINilpotent/PaperI/ExampleThreshold/Metric.lean) gives the bound including the supremum norm. The same file states the equivalence as Examples.Pulse.threshold, already on this restricted class of examples. See also [the logarithmic growth example](QINilpotent/PaperI/ExampleThreshold/Logarithm.lean) and [the smaller, still divergent envelope](QINilpotent/PaperI/ExampleThreshold/Slow.lean).

* [The strip examples](QINilpotent/PaperI/AuditExamples/Strips.lean) and [the divergent-envelope examples](QINilpotent/PaperI/AuditExamples/Threshold.lean) give regular hulls with the scalar projections, the weak ideal and the velocity integrals of the general statements. [Examples.Heis.sharp](QINilpotent/PaperI/AuditThreshold/Sharp.lean) combines the two directions of the integral test on Heisenberg hulls.

* [The Riemannian examples](QINilpotent/PaperI/AuditEngel/Theorem.lean) use smooth left-invariant Riemannian distances built on the exponential groups. This includes the mixed Engel example, the strips and the sharp counterexamples.

* [Main.threshold](QINilpotent/PaperI/TangentThreshold/Theorem.lean) starts with the growth bound on the given Riemannian group. Convergence holds in operator norm for all common cuts when the growth integral converges. The separate angular estimate also applies when that integral diverges.

### §21, choices

* [Cocycle.Marked.simultaneous](QINilpotent/PaperI/Simultaneous/Theorem.lean) gives the lift for prescribed cuts and a prescribed linear extension, including the ordinary second marking. [Matches](QINilpotent/PaperI/Compatible/Matches.lean) is equivalent to equality modulo the intrinsic third term. [LayerMap](QINilpotent/PaperI/Compatible/Map.lean) and [transfer](QINilpotent/PaperI/Compatible/Simultaneous.lean) handle both inclusion and constant conjugation.
* The [relative equations](QINilpotent/PaperI/RelativeSecond/Equations.lean) and [integration by parts](QINilpotent/PaperI/TwistedSecond/Offset.lean) give the second-layer shift. [Abelian.mem](QINilpotent/PaperI/GaugeConstant/Commutator.lean) integrates a derived element into the group commutator subgroup. [Realising.compare](QINilpotent/PaperI/GaugeConstant/Theorem.lean) and [Realising.normalise](QINilpotent/PaperI/GaugeConstant/Normal.lean) finish pr:simultaneous for arbitrary centred realisations of the other ideal.

* [Ambiguity.th_ambiguity](QINilpotent/PaperI/Ambiguity/Theorem.lean) gives a unique Lie derivation relating two lifts. The [powers on a row kernel](QINilpotent/PaperI/AmbiguityPair/Kernel.lean) imply a common [off-diagonal coefficient](QINilpotent/PaperI/AmbiguityPair/Common.lean). [Symmetry](QINilpotent/PaperI/Ambiguity/Symmetric.lean) then forces vanishing on the second term. [Shear.compose](QINilpotent/PaperI/Ambiguity/Shear.lean) proves additivity and [ordinary_component](QINilpotent/PaperI/Ambiguity/Ordinary.lean) gives the extra containment for equal ordinary markings.

* [Ambiguity.unique_row](QINilpotent/PaperI/UniqueRows/Theorem.lean) gives convergence to the same ordinary second component for all cuts, on each scalar row killing the passive brackets. The [decomposition](QINilpotent/PaperI/UniqueRows/Decompose.lean) and [one-third bound](QINilpotent/PaperI/UniqueRows/Regular.lean) work also with zero active rows.
* [Choices.exhaustion](QINilpotent/PaperI/ChoiceFlag/Exhaustion.lean) supplies a sequence of standard flag cuts starting at zero, increasing to the non-invariant part and commuting with every equivariant projection. [Comparison of well-separated scales](QINilpotent/PaperI/ChoiceFlag/Separated.lean) uses the estimate for the inverse derivative.

* [The scalar variation](QINilpotent/PaperI/ChoiceBands/Variation.lean) is finite on each band. The [series on a fixed cut](QINilpotent/PaperI/ChoiceBands/Series.lean) and [dominated convergence](QINilpotent/PaperI/ChoiceBands/Summable.lean) give the prescribed common limit on the subspace of summable variation. Outside this subspace [the two signs](QINilpotent/PaperI/ChoiceBands/Signs.lean) give arbitrarily large values beyond any initial segment.
* [Successive hyperplanes](QINilpotent/PaperI/ChoiceDetection/Hyperplane.lean) and [interleaving](QINilpotent/PaperI/ChoiceDetection/Interleave.lean) give a single increasing [detecting sequence](QINilpotent/PaperI/ChoiceDetection/Bounded.lean). [Prescribing the extension](QINilpotent/PaperI/ChoiceLimit/Extend.lean) proves [the affine description and slices](QINilpotent/PaperI/ChoiceLimit/Theorem.lean) whenever the scalar tests are locally matrix coefficients. [Finite tuples](QINilpotent/PaperI/ChoiceTuple/Theorem.lean) may have different codomains. [Pairing](QINilpotent/PaperI/ChoiceTuple/Pair.lean) and [compatibility of primitives](QINilpotent/PaperI/ChoiceTuple/Primitive.lean) give this property for projected fields.

* [Choices.Entry](QINilpotent/PaperI/ChoiceTuple/Entry.lean) keeps the constant and variable parts separate. The [ordinary entry](QINilpotent/PaperI/ChoiceMark/Actual.lean) evaluates on the original cocycle. The [intrinsic entry](QINilpotent/PaperI/ChoiceMark/Intrinsic.lean) is the map modulo the third term, with agreement characterised by Matches. The [full entry](QINilpotent/PaperI/ChoiceLift/Fields.lean) uses the chosen partial inverse of the bracket. Its [residual on a cycle](QINilpotent/PaperI/ChoiceLift/Limit.lean) gives convergence for every fixed splitting. [Choices.full_lift](QINilpotent/PaperI/ChoiceLift/Theorem.lean) and [Cocycle.Marked.specified_lift](QINilpotent/PaperI/ChoiceLift/Stationary.lean) show that its actual value is the required Lie isomorphism. This proves th:allchoices and, with the compatibility and derivation results, intro:choices.

* [Horizontal sections](QINilpotent/PaperI/ChoiceCentre/Section.lean) give splittings vanishing on a prescribed complement. [Choices.graph_formula](QINilpotent/PaperI/ChoiceCentre/Theorem.lean) proves eq:horlift for an arbitrary graph lift. The two mixed terms agree by [integration by parts](QINilpotent/PaperI/ChoiceGraph/Graph.lean). [The difference of two lifts](QINilpotent/PaperI/ChoiceCentre/Difference.lean) of a fixed intrinsic map is a unique linear map from the abelianisation to the third intrinsic term, and [every such change](QINilpotent/PaperI/ChoiceCentre/Translation.lean) produces a lift.

* [RegularHull.complete_choices](QINilpotent/PaperI/AuditChoice/Theorem.lean) allows arbitrary domains of a single common limit extension. [RegularHull.specified_simultaneous](QINilpotent/PaperI/AuditCompatibility/Lift.lean) works on all attained quotients at once. [RegularHull.ambiguity](QINilpotent/PaperI/AuditCompatibility/Ambiguity.lean) compares the resulting maps for two partial extensions and any ordinary second projection detecting the second quotient.

* On the original groups [Main.least_centred](QINilpotent/PaperI/AuditTangentChoice/Entries.lean) supplies a centred realisation of the least ideal. [Main.simultaneous_partial](QINilpotent/PaperI/AuditTangentChoice/Extension.lean) gives one lift on all the attained quotients for a prescribed partial extension of the limit. [Main.ambiguity](QINilpotent/PaperI/AuditTangentChoice/Ambiguity.lean) identifies the change between lifts. [Main.affine_choices](QINilpotent/PaperI/AuditTangentChoice/Theorem.lean) describes all finite tuples of readings on these quotients. The [almost everywhere comparison](QINilpotent/PaperI/AuditTangentChoice/Congruence.lean) makes this independent of representatives.

## Verification

Run `python3 check.py` from this directory. Add `--replay` to check the proof
terms and their library dependencies again in a fresh kernel. The [inventory](inventory.json)
records which version of each statement is being compared. The [external result
register](EXTERNAL_RESULTS.md) lists the separate conditional theorems.
