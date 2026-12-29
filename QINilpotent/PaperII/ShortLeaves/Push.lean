module

public import QINilpotent.PaperII.ShortArea.Push
public import QINilpotent.PaperII.ShortLeaves.Contact

/-! Area formula and degree on the projected leaf. If the orbit is single then all preimages of a typical point may be used. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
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

namespace Projected

omit [LocallyCompactSpace N] [IsIsometricSMul N N] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [SecondCountableTopology G] [BorelSpace G] [IsHaarMeasure μ] in
theorem area : AreaMap H μ P.F P.s :=
  ⟨P.F_lip,P.growth,P.sheet.law.measurable,P.sheet.regular.mono fun _ h => h.mp⟩

omit [LocallyCompactSpace N] [IsIsometricSMul N N] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [SecondCountableTopology G] [BorelSpace G] [IsHaarMeasure μ] in
theorem all_area (a : Single J (d.row 0)) : AreaMap H μ P.F univ :=
  ⟨P.F_lip,P.growth,MeasurableSet.univ,by
    filter_upwards [P.sheet.regular,P.full a] with x h m _
    exact h.mp m⟩

omit [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem degree : ∃ a : ℝ, a ≠ 0 ∧ Density μ e D P.F P.s a := by
  obtain ⟨a,t⟩ := constant_density P.sheet.law P.growth
  obtain ⟨φ,h⟩ := P.sheet.nz
  exact ⟨a,fun z => h (by rw [t φ,z,zero_mul]),t⟩

omit [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem pull_ae {p : G → Prop} (h : ∀ᵐ y ∂μ, p y) :
    ∀ᵐ x ∂μ, x ∈ P.s → p (P.F x) := by
  have t := regular_preimage D μ e P.F_lip (s := {y | ¬p y}) (ae_iff.mp h)
  have q : ∀ᵐ x ∂μ, x ∉ {x | pansuAt D P.F x ∧ signed e D P.F x ≠ 0} ∩ P.F ⁻¹' {y | ¬p y} := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using t
  filter_upwards [H.ae_pansu μ P.F_lip,P.sheet.regular,q] with x k m n hx
  exact of_not_not fun u => n ⟨⟨k,m.mp hx⟩,u⟩

end Projected

end QINilpotent.PaperII.Short
