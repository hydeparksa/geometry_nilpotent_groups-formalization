# External theorem register

**One published theorem is used as an explicit hypothesis.** Its precise scope and applications are recorded below. No new axiom is declared.

Only a result explicitly cited in the frozen 26 December 2026 manuscripts and verified in a reputable, peer-reviewed journal may be used as an external hypothesis. The [citation inventory](inventory.json) fixes the cited passages. The [literature audit](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/review/citation-check.md) is a starting point for verification. A journal citation with a locator verified only against a preprint is insufficient.

For every use, record the published authors, title, journal, volume, year, pages, DOI and Zbl number where available, published theorem number and page, the exact Lean proposition, the proof of every hypothesis at each application, and all downstream results. Keep external propositions explicit in theorem types. A citation in a cited work conveys no permission.

## Fischer and Ruzhansky, heat kernel theorem

Veronique Fischer and Michael Ruzhansky, [*Sobolev spaces on graded Lie groups*](https://aif.centre-mersenne.org/item/AIF_2017__67_4_1671_0/), Annales de l’Institut Fourier 67 (2017), no. 4, 1671–1723. [DOI 10.5802/aif.3119](https://doi.org/10.5802/aif.3119), [Zbl 1403.22011](https://zbmath.org/1403.22011). Cited as FR in [Paper I §3, lines 316–328](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/estimates.tex#L319).

The [journal PDF](https://www.numdam.org/item/AIF_2017__67_4_1671_0.pdf#page=13) was checked directly. The grading and homogeneous dimension are in §2.1, pp. 1676–78. Definition 2.7 on p. 1681 describes the Rockland condition. The quadratic form in §2.3 on p. 1682 is nonnegative, as verified in the typeset formula. The result used is **Theorem 2.8, pp. 1682–83**, in particular (2.9), (2.11) and the smoothness and equation immediately following (2.11).

The exact argument in [EstimateFR/Statement.lean](QINilpotent/PaperI/EstimateFR/Statement.lean) is `QINilpotent.PaperI.Estimates.Heat.FischerRuzhansky`. With the namespaces of that file open it is the proposition

```lean
Graded A ν → ∀ {P : Operator ι} {d : ℕ}, PositiveRockland.{u} A ν C X P d →
  Nonempty (KernelData A ν C X P d)
```

## Exact scope of the heat hypothesis

[Heat.input_iff](QINilpotent/PaperI/HeatHaar/Theorem.lean) reduces the input used in the classification to the preceding implication on non-trivial free groups, with Lebesgue measure in an adapted homogeneous basis and with the representation spaces in the smallest universe. It proves the converse as well.

* **Hilbert spaces.** Fix a non-zero vector \(x\) in an irreducible unitary representation. The functions \(g\mapsto\langle \pi(g)x,y\rangle\) separate the vectors \(y\). Indeed their common kernel is closed and invariant and does not contain \(x\). [Unitary.small](QINilpotent/PaperI/HeatRepresentations/Small.lean) thus bounds the underlying cardinality by that of the complex-valued functions on the group. The exponential chart identifies the group with a finite-dimensional real vector space. The [change of Hilbert space](QINilpotent/PaperI/HeatRepresentations/Transport.lean) preserves irreducibility and non-triviality. [Unitary.transport_word](QINilpotent/PaperI/HeatRepresentations/Word.lean) intertwines the derived words on smooth vectors. In particular [Operator.rockland_iff](QINilpotent/PaperI/HeatRepresentations/Theorem.lean) allows the test in any universe.
* **Haar measure.** The chosen basis consists of dilation eigenvectors. Its Lebesgue measure gives the unit parallelepiped mass one. [Heat.normalised](QINilpotent/PaperI/HeatHaar/Normalise.lean) uses uniqueness of Haar measure and [KernelData.rescale](QINilpotent/PaperI/HeatHaar/Scale.lean). Multiplying the measure by a positive constant preserves positivity of the operator and divides the kernel by that constant. The weak equation is unchanged.
* **The trivial group.** [Homogeneity in positive degree](QINilpotent/PaperI/HeatHaar/Point.lean) forces the operator to vanish. [Heat.on_point](QINilpotent/PaperI/HeatHaar/Trivial.lean) constructs the constant kernel of mass one and proves its distributional equation in Lean.

## Applications

* [Heat.graded](QINilpotent/PaperI/EstimateFR/Statement.lean) verifies smooth multiplication and inversion in the global exponential chart, contractibility, Haar measure and direct finite positive integral grading with the bracket and dilation laws. [GradedScale.dim](QINilpotent/PaperI/EstimateWeight/Basic.lean) sums the positive weights of an eigenbasis.
* The input to [Heat.solution](QINilpotent/PaperI/EstimateFR/Statement.lean) includes `PositiveRockland` for exactly the indicated operator and degree. Its fields require positive integral degree, left invariance, homogeneity, formal self-adjointness, the [quadratic form on complex test functions](QINilpotent/PaperI/EstimateRockland/Positive.lean) and [injectivity on smooth vectors](QINilpotent/PaperI/EstimateRockland/Invariant.lean) for every nontrivial strongly continuous irreducible unitary representation. At the abstract inversion lemma these are hypotheses on the operator in the statement. A concrete application must supply all six proofs.
* [KernelData](QINilpotent/PaperI/EstimateFR/Kernel.lean) uses complex Schwartz kernels at positive time, mass at time one, scaling from time one, joint smoothness at positive times and the distributional equation on compact real tests supported there. Non-positive times can be filled by zero. No pointwise positivity or extra analytic estimate is assumed.
* [Heat.solution](QINilpotent/PaperI/EstimateFR/Statement.lean) is the point at which the kernel enters the analysis. [KernelData.solution](QINilpotent/PaperI/EstimateFR/Kernel.lean) takes the real part and [proves the time derivative](QINilpotent/PaperI/EstimateFR/Equation.lean) locally. In le:heat, [Heat.inversion_random](QINilpotent/PaperI/HeatRandom/Theorem.lean) applies this result to a weakly measurable random distribution with an almost surely finite bound. [Heat.inversion and Heat.inversion_scaled](QINilpotent/PaperI/EstimateFR/Inversion.lean) treat the versions realised in the space of square-integrable random variables. All three retain the explicit argument.
* [Heat.inversion_positive](QINilpotent/PaperI/HeatSymmetry/Theorem.lean) allows any free word expression of the operator. [Symmetrisation](QINilpotent/PaperI/HeatSymmetry/Symmetrise.lean) preserves its action on tests, Schwartz functions and smooth vectors in every representation. The theorem `Heat.symmetrised_rockland` verifies all six conditions for the expression to which the journal input is applied.
* In co:time the operator is the sum of powered squares of the time system. [Heat.Letters.positive_rockland](QINilpotent/PaperI/EstimateTime/Rockland.lean) supplies the order, invariance, homogeneity for the chosen eigenbasis, formal adjoint identity, nonnegative quadratic form and injectivity. Skew symmetry gives the joint kernel on smooth vectors. The horizontal basis generates the group, so joint invariance is impossible in a nontrivial irreducible representation. The same proof applies with the clock omitted. [Heat.time_letter](QINilpotent/PaperI/EstimateTime/Fixed.lean) uses inversion directly. [Heat.Letters.heat_octave](QINilpotent/PaperI/EstimateTime/Rockland.lean) uses the same fixed operator before the change of variables for [Heat.Drift.time_letter and time_letter_unit](QINilpotent/PaperI/EstimateDrift/Theorem.lean). The random coefficients do not enter the journal theorem. These applications retain the explicit argument.
* [Heat.time_letter_random](QINilpotent/PaperI/AuditTime/Fixed.lean) and [Heat.Drift.time_letter_random](QINilpotent/PaperI/AuditTime/Theorem.lean) use the same fixed positive Rockland operator in the versions with weakly measurable tempered distributions. The change to a random bracket drift and the order estimates are internal.
* [Heat.time_on_list and Heat.Drift.time_on_list](QINilpotent/PaperI/EstimatePotential/Time.lean) quantify the same input over the allowed gradings on a free group. [Potential.free](QINilpotent/PaperI/EstimatePotential/Theorem.lean) constructs the required grading with integral eigenweights, the scaled realisation and the finite order proof from the box bound and the common positive weight factor. Both wrappers then apply the corresponding co:time statement.

* [Heat.Input](QINilpotent/PaperI/TraceHeat/Input.lean) quantifies the same theorem over free models, their bases, Haar measures and permitted gradings. The arguments of [Traces.inversion](QINilpotent/PaperI/TraceHeat/Inversion.lean) use spatial weight one and temporal weight two. [Traces.heat_gain](QINilpotent/PaperI/TraceHeat/Theorem.lean) checks the initial growth bound for the anchored third potential. The two uses are in [the positive case](QINilpotent/PaperI/TracePositive/Theorem.lean) and [the limiting case](QINilpotent/PaperI/TraceZero/Equation.lean) of §11. [Traces.pr_trace](QINilpotent/PaperI/TraceZero/Theorem.lean), [Traces.trace_bounds](QINilpotent/PaperI/TraceZero/Transport.lean) and [Upper.scalar_of_least](QINilpotent/PaperI/UpperAssembly/Theorem.lean) carry this argument explicitly.

* In §14 [IntegralList.invert](QINilpotent/PaperI/UpperInversion/Theorem.lean) uses the drift version of the same time-letter theorem. [IntegralList](QINilpotent/PaperI/UpperLengths/Rational.lean) clears the two denominators with a common spatial unit. The clock has twice this weight and the two letters in every commutator have the spatial weight. [The drift equation](QINilpotent/PaperI/UpperInversion/Equation.lean) verifies equality on every test and [Trial.slopes](QINilpotent/PaperI/UpperPreliminary/Theorem.lean) gives all finite moments and invariance. The [inversion argument](QINilpotent/PaperI/EstimateDrift/Inversion.lean#L39) first invokes the constant-coefficient theorem with zero drift. It then transports the integrated kernels by the proved automorphism. [Trial.closure](QINilpotent/PaperI/UpperInversion/Closure.lean), [the zero coefficients](QINilpotent/PaperI/UpperInversion/Ordinary.lean), [both cases](QINilpotent/PaperI/UpperHeat/Theorem.lean), [the contradiction on a free list](QINilpotent/PaperI/UpperHeat/Impossible.lean), [its pullback](QINilpotent/PaperI/UpperPair/Physical.lean), [the cleaned section](QINilpotent/PaperI/UpperPair/Clean.lean), [pr:pair](QINilpotent/PaperI/UpperPair/Theorem.lean) and [th:class](QINilpotent/PaperI/UpperPair/Class.lean) retain this explicit input.

* After §14 the same input is passed through [the common kernel](QINilpotent/PaperI/MaximalJoint/Common.lean), [the interior estimates](QINilpotent/PaperI/MaximalJoint/Inside.lean) and [the ambient windows](QINilpotent/PaperI/MaximalJoint/Windows.lean) to [the marked theorem](QINilpotent/PaperI/MarkedConclusion/Theorem.lean). It is also explicit in [the discrepancy ideal theorem](QINilpotent/PaperI/MarkedConclusion/Ideal.lean), [the word metric implication](QINilpotent/PaperI/Classification/Forward.lean) and [the classification](QINilpotent/PaperI/Classification/Theorem.lean). These steps use no further heat operator. The reverse implication is independent of the heat kernel. The [Riemannian manifold formulation](QINilpotent/PaperI/AuditModel/Theorem.lean) passes precisely the same hypothesis to the forward implication.

* [RegularHull.th_main and RegularHull.intro_ideal](QINilpotent/PaperI/RegularHull/Theorem.lean) retain the heat hypothesis through the corresponding results for stationary data. The construction of those data is independent of it.

* [Cocycle.Marked.least_lift](QINilpotent/PaperI/Simultaneous/Least.lean) and [Cocycle.Marked.simultaneous](QINilpotent/PaperI/Simultaneous/Theorem.lean) use the same input to construct the lift for prescribed cuts. The [comparison of two gauges](QINilpotent/PaperI/GaugeConstant/Theorem.lean) and the [exact normalisation](QINilpotent/PaperI/GaugeConstant/Normal.lean) apply to any such lift and use no analytic input from outside Lean.

* [Ambiguity.test_of_least](QINilpotent/PaperI/Ambiguity/Detection.lean) uses the heat input through the class and inner power estimates. [Ambiguity.th_ambiguity](QINilpotent/PaperI/Ambiguity/Theorem.lean) retains this argument. The comparison from these estimates alone is [internal](QINilpotent/PaperI/Ambiguity/Compare.lean).

* [Moving.moving_law](QINilpotent/PaperI/MovingResult/Law.lean) and [Moving.th_moving](QINilpotent/PaperI/MovingResult/Theorem.lean) use the marked theorem on the ergodic components. [Ambiguity.unique_row](QINilpotent/PaperI/UniqueRows/Theorem.lean) uses the ambient windows. Each keeps the same heat input. So do the metric version [Moving.th_moving_metric](QINilpotent/PaperI/MovingResult/Metric.lean) and [PansuAt.lifts](QINilpotent/PaperI/MovingZoom/Theorem.lean).

* [Cocycle.Marked.specified_lift](QINilpotent/PaperI/ChoiceLift/Stationary.lean) uses the same hypothesis for the growth estimates on the least ideal. The affine space of possible values in [Choices.Exhaustion.th_allchoices](QINilpotent/PaperI/ChoiceLimit/Theorem.lean) and the one-sequence construction in [Choices.Entry.intro_choices](QINilpotent/PaperI/ChoiceTuple/Theorem.lean) are independent of this input.

* [RegularHull.marked_rigidity](QINilpotent/PaperI/AuditCuts/Theorem.lean) and [RegularHull.least_discrepancy](QINilpotent/PaperI/AuditGauge/Theorem.lean) express the same results using velocity integrals, scalar cuts and weak derivatives on the given probability space. Their conversion lemmas are internal. In particular the existence of the cuts and the comparison of the two notions of attained ideal are independent of the heat theorem.

* [Main.classification](QINilpotent/PaperI/SimplyConnected/Classification.lean) and [Main.lie_classification](QINilpotent/PaperI/SimplyConnected/Lie.lean) pass `Estimates.Heat.Input.{0,w}` to `Scaling.riemannian_classification`. The construction of the exponential chart, the equivalence of the two nilpotence hypotheses, the construction of the hull and both proofs in Paper II are independent of this input.

* [Main.classification_on_groups and Main.lie_classification_on_groups](QINilpotent/PaperI/AuditHypotheses/Theorem.lean) construct Riemannian distances on the two given manifolds and use the same classification. The construction of the metrics, comparison of the distances and change of the coarse density radius do not use the external input.

* [Main.marked_rigidity](QINilpotent/PaperI/TangentHull/Theorem.lean) and [Main.least_discrepancy](QINilpotent/PaperI/TangentHull/Ideal.lean) use the same two marked results in the normalised exponential chart. [RegularHull.specified_simultaneous](QINilpotent/PaperI/AuditCompatibility/Lift.lean) and [RegularHull.ambiguity](QINilpotent/PaperI/AuditCompatibility/Ambiguity.lean) use the input for the corresponding assertions for stationary data in §21. Neither the conversion to scalar cuts nor the comparison of the limit extensions requires a new analytic hypothesis.

* [Moving.moving_metric_law](QINilpotent/PaperI/AuditMoving/Theorem.lean) passes the same input to the moving-basepoint result after constructing the compact metric hull and smoothing the given maps. [Main.moving](QINilpotent/PaperI/TangentMoving/Theorem.lean) applies the metric form to the rebased sequence, with the same heat input. The [test on triple brackets](QINilpotent/PaperI/TangentMoving/Kernel.lean) uses no heat input.

* [Moving.moving_smoothing](QINilpotent/PaperI/MovingChange/Theorem.lean) transfers the conclusion to a prescribed limiting law of any regular smoothing at bounded distance. [Main.moving_agreement](QINilpotent/PaperI/MovingChange/Manifold.lean) uses it on the original manifolds. The [equivalence of the two agreement conditions](QINilpotent/PaperI/MovingChange/Agreement.lean) is independent of the heat hypothesis.

* [RegularHull.weak_simultaneous](QINilpotent/PaperI/AuditChoiceGauge/Simultaneous.lean) and [RegularHull.weak_ambiguity](QINilpotent/PaperI/AuditChoiceGauge/Ambiguity.lean) use the same results for prescribed weak gauges. In tangent coordinates this gives [Main.least_centred](QINilpotent/PaperI/AuditTangentChoice/Entries.lean), [Main.simultaneous](QINilpotent/PaperI/AuditTangentChoice/Simultaneous.lean), [Main.simultaneous_partial](QINilpotent/PaperI/AuditTangentChoice/Extension.lean) and [Main.ambiguity](QINilpotent/PaperI/AuditTangentChoice/Ambiguity.lean). The affine description of the set of markings is independent of the heat hypothesis.

* [Main.marked_class_four](QINilpotent/PaperI/AuditMarked/Theorem.lean) takes the marked isomorphism modulo the fifth terms of the lower central series. Only the existence of the initial lift needs the heat input. The [graded uniqueness](QINilpotent/PaperI/AuditMarked/Graded.lean) and [quotient calculations](QINilpotent/PaperI/AuditMarked/Quotient.lean) are algebraic.

In the actual classification proof the two uses are the trace in §11 and the choice of lengths in §14. Both invoke the same construction of a positive Rockland operator. The proof of the [positive threshold theorem](QINilpotent/PaperI/TangentThreshold/Theorem.lean) uses neither. These dependencies are checked directly by [Verify.lean](Verify.lean).

Use `python3 check.py --list-heat` for the list of declarations whose theorem types mention either form of the input. [The verifier](Verify.lean) obtains these names from the compiled terms, including any applications in intermediate lemmas.

## Index of theorem types

All names below have prefix `QINilpotent.PaperI.` The list includes every theorem whose type mentions `Estimates.Heat.FischerRuzhansky` or `Estimates.Heat.Input` directly. Some entries explain the input itself. For instance, `on_point` proves the trivial case and `input_iff` identifies an equivalent hypothesis. [The project check](check.py) compares this index with the compiled theorem types.

<details>
<summary>Show the declarations by Lean file</summary>

| File in Paper I | Theorems |
| --- | --- |
| [Ambiguity/Detection](QINilpotent/PaperI/Ambiguity/Detection.lean) | `Ambiguity.test_of_least` |
| [Ambiguity/Theorem](QINilpotent/PaperI/Ambiguity/Theorem.lean) | `Ambiguity.th_ambiguity` |
| [AuditChoiceGauge/Ambiguity](QINilpotent/PaperI/AuditChoiceGauge/Ambiguity.lean) | `Hull.RegularHull.weak_ambiguity` |
| [AuditChoiceGauge/Simultaneous](QINilpotent/PaperI/AuditChoiceGauge/Simultaneous.lean) | `Hull.RegularHull.weak_simultaneous` |
| [AuditCompatibility/Ambiguity](QINilpotent/PaperI/AuditCompatibility/Ambiguity.lean) | `Hull.RegularHull.ambiguity` |
| [AuditCompatibility/Lift](QINilpotent/PaperI/AuditCompatibility/Lift.lean) | `Hull.RegularHull.specified_simultaneous` |
| [AuditCuts/Theorem](QINilpotent/PaperI/AuditCuts/Theorem.lean) | `Hull.RegularHull.marked_rigidity` |
| [AuditGauge/Theorem](QINilpotent/PaperI/AuditGauge/Theorem.lean) | `Hull.RegularHull.least_discrepancy` |
| [AuditHypotheses/Theorem](QINilpotent/PaperI/AuditHypotheses/Theorem.lean) | `Main.classification_on_groups`, `Main.lie_classification_on_groups` |
| [AuditMarked/Theorem](QINilpotent/PaperI/AuditMarked/Theorem.lean) | `Main.marked_class_four` |
| [AuditModel/Theorem](QINilpotent/PaperI/AuditModel/Theorem.lean) | `Scaling.riemannian_classification` |
| [AuditMoving/Law](QINilpotent/PaperI/AuditMoving/Law.lean) | `Moving.moving_density` |
| [AuditMoving/Theorem](QINilpotent/PaperI/AuditMoving/Theorem.lean) | `Moving.moving_metric_law` |
| [AuditTangentChoice/Ambiguity](QINilpotent/PaperI/AuditTangentChoice/Ambiguity.lean) | `Main.ambiguity` |
| [AuditTangentChoice/Entries](QINilpotent/PaperI/AuditTangentChoice/Entries.lean) | `Main.least_centred` |
| [AuditTangentChoice/Extension](QINilpotent/PaperI/AuditTangentChoice/Extension.lean) | `Main.simultaneous_partial` |
| [AuditTangentChoice/Simultaneous](QINilpotent/PaperI/AuditTangentChoice/Simultaneous.lean) | `Main.simultaneous` |
| [AuditTime/Fixed](QINilpotent/PaperI/AuditTime/Fixed.lean) | `Estimates.Heat.time_letter_random` |
| [AuditTime/Theorem](QINilpotent/PaperI/AuditTime/Theorem.lean) | `Estimates.Heat.Drift.time_letter_random` |
| [ChoiceLift/Stationary](QINilpotent/PaperI/ChoiceLift/Stationary.lean) | `Scaling.Cocycle.Marked.specified_lift` |
| [Classification/Forward](QINilpotent/PaperI/Classification/Forward.lean) | `Scaling.iso_of_word` |
| [Classification/Theorem](QINilpotent/PaperI/Classification/Theorem.lean) | `Scaling.classification`, `Scaling.iso_of_quasi` |
| [EstimateDrift/Inversion](QINilpotent/PaperI/EstimateDrift/Inversion.lean) | `Estimates.Heat.Drift.invert_twisted` |
| [EstimateDrift/Theorem](QINilpotent/PaperI/EstimateDrift/Theorem.lean) | `Estimates.Heat.Drift.time_letter`, `Estimates.Heat.Drift.time_letter_unit` |
| [EstimateFR/Inversion](QINilpotent/PaperI/EstimateFR/Inversion.lean) | `Estimates.Heat.inversion`, `Estimates.Heat.inversion_scaled` |
| [EstimateFR/Statement](QINilpotent/PaperI/EstimateFR/Statement.lean) | `Estimates.Heat.solution` |
| [EstimatePotential/Time](QINilpotent/PaperI/EstimatePotential/Time.lean) | `Estimates.Heat.Drift.time_on_list`, `Estimates.Heat.time_on_list` |
| [EstimateTime/Fixed](QINilpotent/PaperI/EstimateTime/Fixed.lean) | `Estimates.Heat.time_letter` |
| [EstimateTime/Rockland](QINilpotent/PaperI/EstimateTime/Rockland.lean) | `Estimates.Heat.Letters.heat_octave` |
| [HeatHaar/Normalise](QINilpotent/PaperI/HeatHaar/Normalise.lean) | `Estimates.Heat.normalised` |
| [HeatHaar/Theorem](QINilpotent/PaperI/HeatHaar/Theorem.lean) | `Estimates.Heat.input_iff` |
| [HeatHaar/Trivial](QINilpotent/PaperI/HeatHaar/Trivial.lean) | `Estimates.Heat.on_point` |
| [HeatRandom/Theorem](QINilpotent/PaperI/HeatRandom/Theorem.lean) | `Estimates.Heat.inversion_random` |
| [HeatRepresentations/Theorem](QINilpotent/PaperI/HeatRepresentations/Theorem.lean) | `Estimates.Heat.FischerRuzhansky.change`, `Estimates.Heat.fischerRuzhansky_iff` |
| [HeatSymmetry/Theorem](QINilpotent/PaperI/HeatSymmetry/Theorem.lean) | `Estimates.Heat.inversion_positive` |
| [MarkedConclusion/Ideal](QINilpotent/PaperI/MarkedConclusion/Ideal.lean) | `Scaling.Cocycle.Marked.intro_ideal` |
| [MarkedConclusion/Theorem](QINilpotent/PaperI/MarkedConclusion/Theorem.lean) | `Scaling.Cocycle.Marked.th_main` |
| [MaximalJoint/Common](QINilpotent/PaperI/MaximalJoint/Common.lean) | `OneThird.common_of_least` |
| [MaximalJoint/Inside](QINilpotent/PaperI/MaximalJoint/Inside.lean) | `OneThird.inside_of_least` |
| [MaximalJoint/Windows](QINilpotent/PaperI/MaximalJoint/Windows.lean) | `OneThird.windows_of_least` |
| [MovingChange/Manifold](QINilpotent/PaperI/MovingChange/Manifold.lean) | `Main.moving_agreement` |
| [MovingChange/Theorem](QINilpotent/PaperI/MovingChange/Theorem.lean) | `Moving.moving_smoothing` |
| [MovingLift/Component](QINilpotent/PaperI/MovingLift/Component.lean) | `Moving.component_liftable` |
| [MovingResult/Cone](QINilpotent/PaperI/MovingResult/Cone.lean) | `Moving.moving_cone` |
| [MovingResult/Law](QINilpotent/PaperI/MovingResult/Law.lean) | `Moving.moving_law` |
| [MovingResult/Metric](QINilpotent/PaperI/MovingResult/Metric.lean) | `Moving.th_moving_metric` |
| [MovingResult/Theorem](QINilpotent/PaperI/MovingResult/Theorem.lean) | `Moving.th_moving`, `Moving.th_moving_full` |
| [MovingZoom/Theorem](QINilpotent/PaperI/MovingZoom/Theorem.lean) | `Moving.PansuAt.lifts` |
| [RegularHull/Theorem](QINilpotent/PaperI/RegularHull/Theorem.lean) | `Hull.RegularHull.intro_ideal`, `Hull.RegularHull.th_main` |
| [SimplyConnected/Classification](QINilpotent/PaperI/SimplyConnected/Classification.lean) | `Main.classification` |
| [SimplyConnected/Lie](QINilpotent/PaperI/SimplyConnected/Lie.lean) | `Main.lie_classification` |
| [Simultaneous/Least](QINilpotent/PaperI/Simultaneous/Least.lean) | `Scaling.Cocycle.Marked.least_lift` |
| [Simultaneous/Theorem](QINilpotent/PaperI/Simultaneous/Theorem.lean) | `Scaling.Cocycle.Marked.simultaneous` |
| [TangentHull/Ideal](QINilpotent/PaperI/TangentHull/Ideal.lean) | `Main.least_discrepancy` |
| [TangentHull/Theorem](QINilpotent/PaperI/TangentHull/Theorem.lean) | `Main.marked_rigidity` |
| [TangentMoving/Theorem](QINilpotent/PaperI/TangentMoving/Theorem.lean) | `Main.moving` |
| [TraceAdapt/Temporal](QINilpotent/PaperI/TraceAdapt/Temporal.lean) | `Traces.Plan.temporal_density`, `Traces.Plan.time_arms` |
| [TraceCloser/Costs](QINilpotent/PaperI/TraceCloser/Costs.lean) | `Traces.Plan.close_costs`, `Traces.Plan.second_defect` |
| [TraceCloser/High](QINilpotent/PaperI/TraceCloser/High.lean) | `Traces.Plan.second_high` |
| [TraceCloser/Theorem](QINilpotent/PaperI/TraceCloser/Theorem.lean) | `Traces.Plan.kclose` |
| [TraceHeat/Inversion](QINilpotent/PaperI/TraceHeat/Inversion.lean) | `Traces.inversion` |
| [TraceHeat/Theorem](QINilpotent/PaperI/TraceHeat/Theorem.lean) | `Traces.heat_gain` |
| [TracePositive/Theorem](QINilpotent/PaperI/TracePositive/Theorem.lean) | `Traces.Plan.depth_zero`, `Traces.Plan.mixed_full`, `Traces.Plan.positive_gain`, `Traces.Plan.positive_return` |
| [TraceZero/Equation](QINilpotent/PaperI/TraceZero/Equation.lean) | `Traces.Plan.zero_equation`, `Traces.Plan.zero_gain` |
| [TraceZero/Error](QINilpotent/PaperI/TraceZero/Error.lean) | `Traces.Plan.error_zero` |
| [TraceZero/Primitive](QINilpotent/PaperI/TraceZero/Primitive.lean) | `Traces.Plan.primitive` |
| [TraceZero/Result](QINilpotent/PaperI/TraceZero/Result.lean) | `Traces.Plan.result` |
| [TraceZero/Source](QINilpotent/PaperI/TraceZero/Source.lean) | `Traces.Source.result` |
| [TraceZero/Theorem](QINilpotent/PaperI/TraceZero/Theorem.lean) | `Traces.pr_trace` |
| [TraceZero/Transport](QINilpotent/PaperI/TraceZero/Transport.lean) | `Traces.trace_bounds` |
| [UniqueRows/Data](QINilpotent/PaperI/UniqueRows/Data.lean) | `Ambiguity.regular_data` |
| [UniqueRows/Theorem](QINilpotent/PaperI/UniqueRows/Theorem.lean) | `Ambiguity.unique_row` |
| [UpperAssembly/Theorem](QINilpotent/PaperI/UpperAssembly/Theorem.lean) | `Upper.scalar_of_least` |
| [UpperHeat/Impossible](QINilpotent/PaperI/UpperHeat/Impossible.lean) | `Upper.impossible` |
| [UpperHeat/Theorem](QINilpotent/PaperI/UpperHeat/Theorem.lean) | `Upper.Trial.heat`, `Upper.Trial.improvement` |
| [UpperInversion/Closure](QINilpotent/PaperI/UpperInversion/Closure.lean) | `Upper.Trial.closure` |
| [UpperInversion/Ordinary](QINilpotent/PaperI/UpperInversion/Ordinary.lean) | `Upper.Trial.ordinary_heat` |
| [UpperInversion/Theorem](QINilpotent/PaperI/UpperInversion/Theorem.lean) | `Upper.IntegralList.invert` |
| [UpperPair/Class](QINilpotent/PaperI/UpperPair/Class.lean) | `Upper.th_class` |
| [UpperPair/Clean](QINilpotent/PaperI/UpperPair/Clean.lean) | `Upper.clean_contradiction` |
| [UpperPair/Physical](QINilpotent/PaperI/UpperPair/Physical.lean) | `Upper.physical` |
| [UpperPair/Theorem](QINilpotent/PaperI/UpperPair/Theorem.lean) | `Upper.pr_pair` |

</details>

## Screening of the 25 sources

Of the 16 journal references only FR supplies a hypothesis. The other 15 are used for context in the drafts or the corresponding arguments have been proved in Lean. In particular Pansu differentiation, the smoothing construction needed here and its uniform estimates are internal.

* Geometry and analysis — Pansu83, Pansu, Breuillard, Magnani, FR, AY, BHT.
* Rigidity and context — Gromov, Sauer, GK, LPT, OW, CO, Lelmi, KMXflag, Xie.

The remaining nine records cannot supply assumptions.

* CdH, Coste and Etingof are books or chapters. The compact subgroup and representation arguments needed here are internal. [The alternative proof of the flag theorem](REPAIRS.md#i-asymmetric-weights-without-curve-selection) avoids curve selection.
* KMX, KMXnr, KMXspectral, Das, DLT and MST are preprints. The Lipschitz approximation and [both divergence identities of Paper II §3](REPAIRS.md#ii-divergence) are proved in Lean. Contextual comparisons introduce no dependencies in the proofs.
