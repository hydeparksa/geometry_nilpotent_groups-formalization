module

public import QINilpotent.PaperII.ShortProbes.Signal

/-! The finite family of complex observations determines the horizontal displacement and its parameters. Each observation is bounded on the entire projected leaf. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
open Complex
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e' : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {Q : Stratified e' D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    (P : Projected d H Q μ)
    {σ : ℂ →L[ℝ] d.row 0} {x y : G}

structure PrincipalPlane (d : Loss.System J T W)
    (e : ExpChart G L) (i : d.row 0 →ₗ[ℝ] L) (σ : ℂ →L[ℝ] d.row 0) : Prop where
  single : Single J (d.row 0)
  flat : Graph.Flat e i σ
  pair : Projection.Pair σ
  scaled : ∀ s, Projection.Scaled (parameter d s)

namespace Projected

noncomputable def observation (σ : ℂ →L[ℝ] d.row 0) (r : Probe d σ) (x : G) :=
  probe r (P.g x)

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem observation_bounded (r : Probe d σ) : Cost 0 (P.observation σ r) := by
  obtain ⟨B,h⟩ := P.bounds
  apply Cost.bounded (C := ‖probe r‖ * B)
  intro x
  exact ((probe r).le_opNorm _).trans (mul_le_mul_of_nonneg_left (h x).1 (norm_nonneg _))

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem observation_lip (r : Probe d σ) : LocallyLipschitz (P.observation σ r) :=
  (probe r).lipschitzWith.locallyLipschitz.comp P.g_local

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem observation_level (A : PrincipalPlane d e i σ)
    (h : Level (P.observation σ) (fun _ => True) x y) : P.g x = P.g y := by
  rw [← reconstruct d (P.g x),← reconstruct d (P.g y),P.top,P.top]
  congr 1
  refine Finset.sum_congr rfl fun s _ => congrArg Subtype.val ?_
  exact form_separates A.pair (A.scaled s) (fun k => h ⟨s,k⟩ trivial)

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem global : ∃ K : ℝ≥0, LipschitzWith K P.F := by
  obtain ⟨_,l⟩ := P.lipschitz
  obtain ⟨_,q⟩ := RowCriterion.lip H Q P.projection
  exact ⟨_,q.comp l⟩

theorem signal_ae (A : PrincipalPlane d e i σ) :
    ∀ᵐ x ∂μ, ∀ (r : Probe d σ) (v : d.row 0),
      relativeD H P.F (P.observation σ r) x v = signal r (P.u x) v := by
  filter_upwards [P.relative,P.sheet.regular,P.full A.single,
    ae_all_iff.mpr fun r : Probe d σ =>
      Admissible.chain H μ P.g_local (probe r).differentiable] with x g q s t r v
  have b := t r
  rw [ContinuousLinearMap.fderiv] at b
  change diff e i (probe r ∘ P.g) x (back H P.F x v) = _
  rw [b,LinearMap.comp_apply,g s,block_back H P.F_lip (q.mp s)]
  rfl

end Projected

end QINilpotent.PaperII.Short
