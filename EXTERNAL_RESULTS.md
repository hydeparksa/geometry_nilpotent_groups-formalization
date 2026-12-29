# External theorem register

**The classification and both proofs of affinity are independent of external theorem hypotheses.** [Lemma 3.4 of Paper I](https://github.com/hydeparksa/qi-nilpotent-current/blob/d8ea7edeccad298490a2009330ca567d6ae23d1d/final-paper/rigidity/estimates.tex#L329) and both Lean applications use a direct estimate. The library also preserves the more general inversion lemma and time-letter corollary of the [earlier §3.4](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/estimates.tex#L317). These supplementary results take the Fischer–Ruzhansky hypothesis explicitly. No new axiom is declared.

Only a result explicitly cited in the frozen 26 December 2026 manuscripts and verified in a reputable, peer-reviewed journal may be used as an external hypothesis. The [citation inventory](inventory.json) fixes the cited passages. The [literature audit](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/review/citation-check.md) is a starting point for verification. A journal citation with a locator verified only against a preprint is insufficient.

For every use, record the published authors, title, journal, volume, year, pages, DOI and Zbl number where available, published theorem number and page, the exact Lean proposition, the proof of every hypothesis at each application, and all downstream results. Keep external propositions explicit in theorem types. A citation in a cited work conveys no permission.

## Direct estimates used in the classification

Both Lean applications have a time letter. In [§11](QINilpotent/PaperI/TraceHeat/Inversion.lean) there are no auxiliary directions. In [§14](QINilpotent/PaperI/UpperInversion/Theorem.lean) a second derivative is available in every auxiliary direction. Only the earlier corollary allows arbitrary positive auxiliary powers. The labels `le:heat` and `co:time` below refer to that earlier revision.

* The [fixed system](QINilpotent/PaperI/EstimateEnergy/Fixed.lean) is treated by a [local averaging estimate](QINilpotent/PaperI/EstimateEnergy/LocalAverage.lean) and [iteration on nested balls](QINilpotent/PaperI/EstimateEnergy/LocalIteration.lean). The second average can be [passed through the distribution](QINilpotent/PaperI/EstimateEnergy/InterchangeConvolution.lean). Its [moment cancellation](QINilpotent/PaperI/EstimateEnergy/AveragePair.lean) and [Taylor bound](QINilpotent/PaperI/EstimateEnergy/TaylorDecay.lean) give the prescribed decay. A [scale argument](QINilpotent/PaperI/EstimateEnergy/Interior.lean) then yields a square majorant, which [controls the original pairings](QINilpotent/PaperI/EstimateEnergy/Recover.lean).
* The [two applications on potentials](QINilpotent/PaperI/EstimateEnergy/Potentials.lean) share this proof. In §11 [the trace estimate](QINilpotent/PaperI/TraceHeat/Theorem.lean) is used for both [positive](QINilpotent/PaperI/TracePositive/Theorem.lean) and [zero](QINilpotent/PaperI/TraceZero/Equation.lean) height. In §14 [the change of variables](QINilpotent/PaperI/EstimateEnergy/Reduction.lean) removes the bracket drift. The [bound for the inverse change](QINilpotent/PaperI/EstimateEnergy/Drift.lean) uses polynomial moments of the random coefficients.
* [Verify.lean](Verify.lean) follows the proof dependencies of all four classification statements and of marked rigidity. It requires the direct estimate and both applications. It excludes both formulations of the heat hypothesis and every theorem in the index below. It checks the conditional derivations separately. This distinction concerns proof dependencies, even when the same file imports both methods.

## Fischer and Ruzhansky, heat kernel theorem

Veronique Fischer and Michael Ruzhansky, [*Sobolev spaces on graded Lie groups*](https://aif.centre-mersenne.org/item/AIF_2017__67_4_1671_0/), Annales de l’Institut Fourier 67 (2017), no. 4, 1671–1723. [DOI 10.5802/aif.3119](https://doi.org/10.5802/aif.3119), [Zbl 1403.22011](https://zbmath.org/1403.22011). Paper I cites FR in the [remark after Lemma 3.4](https://github.com/hydeparksa/qi-nilpotent-current/blob/d8ea7edeccad298490a2009330ca567d6ae23d1d/final-paper/rigidity/estimates.tex#L604).

The [journal PDF](https://www.numdam.org/item/AIF_2017__67_4_1671_0.pdf#page=13) was checked directly. The grading and homogeneous dimension are in §2.1, pp. 1676–78. Definition 2.7 on p. 1681 describes the Rockland condition. The quadratic form in §2.3 on p. 1682 is nonnegative, as verified in the typeset formula. The result used is **Theorem 2.8, pp. 1682–83**, in particular (2.9), (2.11) and the smoothness and equation immediately following (2.11).

The exact argument in [EstimateFR/Statement.lean](QINilpotent/PaperI/EstimateFR/Statement.lean) is `QINilpotent.PaperI.Estimates.Heat.FischerRuzhansky`. With the namespaces of that file open it is the proposition

```lean
Graded A ν → ∀ {P : Operator ι} {d : ℕ}, PositiveRockland.{u} A ν C X P d →
  Nonempty (KernelData A ν C X P d)
```

## Exact scope of the heat hypothesis

[Heat.input_iff](QINilpotent/PaperI/HeatHaar/Theorem.lean) reduces the [uniform hypothesis on free models](QINilpotent/PaperI/TraceHeat/Input.lean) to the preceding implication on non-trivial free groups, with Lebesgue measure in an adapted homogeneous basis and with the representation spaces in the smallest universe. It proves the converse as well.

* **Hilbert spaces.** Fix a non-zero vector \(x\) in an irreducible unitary representation. The functions \(g\mapsto\langle \pi(g)x,y\rangle\) separate the vectors \(y\). Indeed their common kernel is closed and invariant and does not contain \(x\). [Unitary.small](QINilpotent/PaperI/HeatRepresentations/Small.lean) thus bounds the underlying cardinality by that of the complex-valued functions on the group. The exponential chart identifies the group with a finite-dimensional real vector space. The [change of Hilbert space](QINilpotent/PaperI/HeatRepresentations/Transport.lean) preserves irreducibility and non-triviality. [Unitary.transport_word](QINilpotent/PaperI/HeatRepresentations/Word.lean) intertwines the derived words on smooth vectors. In particular [Operator.rockland_iff](QINilpotent/PaperI/HeatRepresentations/Theorem.lean) allows the test in any universe.
* **Haar measure.** The chosen basis consists of dilation eigenvectors. Its Lebesgue measure gives the unit parallelepiped mass one. [Heat.normalised](QINilpotent/PaperI/HeatHaar/Normalise.lean) uses uniqueness of Haar measure and [KernelData.rescale](QINilpotent/PaperI/HeatHaar/Scale.lean). Multiplying the measure by a positive constant preserves positivity of the operator and divides the kernel by that constant. The weak equation is unchanged.
* **The trivial group.** [Homogeneity in positive degree](QINilpotent/PaperI/HeatHaar/Point.lean) forces the operator to vanish. [Heat.on_point](QINilpotent/PaperI/HeatHaar/Trivial.lean) constructs the constant kernel of mass one and proves its distributional equation in Lean.

## Applications in the supplementary results

* [Heat.graded](QINilpotent/PaperI/EstimateFR/Statement.lean) verifies smooth multiplication and inversion in the global exponential chart, contractibility, Haar measure and direct finite positive integral grading with the bracket and dilation laws. [GradedScale.dim](QINilpotent/PaperI/EstimateWeight/Basic.lean) sums the positive weights of an eigenbasis.
* The input to [Heat.solution](QINilpotent/PaperI/EstimateFR/Statement.lean) includes `PositiveRockland` for exactly the indicated operator and degree. Its fields require positive integral degree, left invariance, homogeneity, formal self-adjointness, the [quadratic form on complex test functions](QINilpotent/PaperI/EstimateRockland/Positive.lean) and [injectivity on smooth vectors](QINilpotent/PaperI/EstimateRockland/Invariant.lean) for every nontrivial strongly continuous irreducible unitary representation. At the abstract inversion lemma these are hypotheses on the operator in the statement. A concrete application must supply all six proofs.
* [KernelData](QINilpotent/PaperI/EstimateFR/Kernel.lean) uses complex Schwartz kernels at positive time, mass at time one, scaling from time one, joint smoothness at positive times and the distributional equation on compact real tests supported there. Non-positive times can be filled by zero. No pointwise positivity or extra analytic estimate is assumed.
* [Heat.solution](QINilpotent/PaperI/EstimateFR/Statement.lean) is the point at which the kernel enters the analysis. [KernelData.solution](QINilpotent/PaperI/EstimateFR/Kernel.lean) takes the real part and [proves the time derivative](QINilpotent/PaperI/EstimateFR/Equation.lean) locally. In le:heat, [Heat.inversion_random](QINilpotent/PaperI/HeatRandom/Theorem.lean) applies this result to a weakly measurable random distribution with an almost surely finite bound. [Heat.inversion and Heat.inversion_scaled](QINilpotent/PaperI/EstimateFR/Inversion.lean) treat the versions realised in the space of square-integrable random variables. All three retain the explicit argument.
* [Heat.inversion_positive](QINilpotent/PaperI/HeatSymmetry/Theorem.lean) allows any free word expression of the operator. [Symmetrisation](QINilpotent/PaperI/HeatSymmetry/Symmetrise.lean) preserves its action on tests, Schwartz functions and smooth vectors in every representation. The theorem `Heat.symmetrised_rockland` verifies all six conditions for the expression to which the journal input is applied.
* In co:time the operator is the sum of powered squares of the time system. [Heat.Letters.positive_rockland](QINilpotent/PaperI/EstimateTime/Rockland.lean) supplies the order, invariance, homogeneity for the chosen eigenbasis, formal adjoint identity, nonnegative quadratic form and injectivity. Skew symmetry gives the joint kernel on smooth vectors. The horizontal basis generates the group, so joint invariance is impossible in a nontrivial irreducible representation. The same proof applies with the clock omitted. [Heat.time_letter](QINilpotent/PaperI/EstimateTime/Fixed.lean) uses inversion directly. [Heat.Letters.heat_octave](QINilpotent/PaperI/EstimateTime/Rockland.lean) uses the same fixed operator before the change of variables for [Heat.Drift.time_letter and time_letter_unit](QINilpotent/PaperI/EstimateDrift/Theorem.lean). The random coefficients do not enter the journal theorem. These applications retain the explicit argument.
* [Heat.time_letter_random](QINilpotent/PaperI/AuditTime/Fixed.lean) and [Heat.Drift.time_letter_random](QINilpotent/PaperI/AuditTime/Theorem.lean) use the same fixed positive Rockland operator in the versions with weakly measurable tempered distributions. The change to a random bracket drift and the order estimates are internal.
* [Heat.time_on_list and Heat.Drift.time_on_list](QINilpotent/PaperI/EstimatePotential/Time.lean) quantify the same input over the allowed gradings on a free group. [Potential.free](QINilpotent/PaperI/EstimatePotential/Theorem.lean) constructs the required grading with integral eigenweights, the scaled realisation and the finite order proof from the box bound and the common positive weight factor. Both wrappers then apply the corresponding co:time statement.

Use `python3 check.py --list-heat` for the list of declarations whose theorem types mention either form of the input. [The verifier](Verify.lean) obtains these names from the compiled terms, including any applications in intermediate lemmas.

## Index of theorem types

All names below have prefix `QINilpotent.PaperI.` The list includes all 19 theorems whose types mention `Estimates.Heat.FischerRuzhansky` or `Estimates.Heat.Input` directly. Some entries explain the input itself. For instance, `on_point` proves the trivial case and `input_iff` identifies an equivalent hypothesis. [The project check](check.py) compares this index with the compiled theorem types.

<details>
<summary>Show the declarations by Lean file</summary>

| File in Paper I | Theorems |
| --- | --- |
| [AuditTime/Fixed](QINilpotent/PaperI/AuditTime/Fixed.lean) | `Estimates.Heat.time_letter_random` |
| [AuditTime/Theorem](QINilpotent/PaperI/AuditTime/Theorem.lean) | `Estimates.Heat.Drift.time_letter_random` |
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

</details>

## Screening of the 25 sources

Of the 16 journal references only FR supplies a hypothesis in the supplementary results. The other 15 are used for context in the drafts or the corresponding arguments have been proved in Lean. In particular Pansu differentiation, the smoothing construction needed here and its uniform estimates are internal.

* Geometry and analysis — Pansu83, Pansu, Breuillard, Magnani, FR, AY, BHT.
* Rigidity and context — Gromov, Sauer, GK, LPT, OW, CO, Lelmi, KMXflag, Xie.

The remaining nine records cannot supply assumptions.

* CdH, Coste and Etingof are books or chapters. The compact subgroup and representation arguments needed here are internal. [The alternative proof of the flag theorem](REPAIRS.md#i-asymmetric-weights-without-curve-selection) avoids curve selection.
* KMX, KMXnr, KMXspectral, Das, DLT and MST are preprints. The Lipschitz approximation and [both divergence identities of Paper II §3](REPAIRS.md#ii-divergence) are proved in Lean. Contextual comparisons introduce no dependencies in the proofs.
