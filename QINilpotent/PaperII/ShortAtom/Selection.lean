module

public import QINilpotent.PaperII.ShortAtom.Indicator

/-! Pass back to the source with a non-cancelling scalar level. The conclusion keeps the signed test required for the next selection. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Complex Stratified Admissible Fibres Area Short
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s : Set G}
    (h : AreaMap H μ F s) {b : G → ℝ}
include h

theorem restrict_push {A : Set G} (m : MeasurableSet A) (φ : Kernel e) :
    ((∫ x in s ∩ A, φ.val (F x) * signed e D F x ∂μ : ℝ) : ℂ) =
      ∫ y, φ.val y • fibreSum e D F s (A.indicator (fun _ => 1)) y ∂μ := by
  let f : G → ℂ := fun _ => 1
  have t := ((signed_local H μ h.lip).smul_continuous (show Continuous f from
    continuous_const)).indicator m
  rw [Set.indicator_smul] at t
  rw [h.push (measurable_const.indicator m).aestronglyMeasurable
    (t.mono_measure Measure.restrict_le_self) (test_compact φ) (test_cont φ),← integral_complex_ofReal,
    inter_comm,← Measure.restrict_restrict m,← integral_indicator m]
  apply integral_congr_ae
  filter_upwards with x
  by_cases q : x ∈ A
  · rw [indicator_of_mem q,indicator_of_mem q,Complex.real_smul,Complex.real_smul,
      Complex.ofReal_mul,mul_one]
  rw [indicator_of_notMem q,indicator_of_notMem q,smul_zero,smul_zero]

theorem some_fibre (c : Contributes μ e D F s) (p : G → Prop) (q : ∀ᵐ y ∂μ, p y) :
    ∃ y, p y ∧ fibreSum e D F s (fun _ => 1) y ≠ 0 := by
  obtain ⟨φ,u⟩ := c
  have t := restrict_push h MeasurableSet.univ φ
  rw [inter_univ,Set.indicator_univ] at t
  by_contra! r
  apply u
  rw [← ofReal_eq_zero,t]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [q] with y m
  rw [r y m,smul_zero]
  rfl

theorem atom (c : Contributes μ e D F s) (a : Continuous b)
    (q : ∀ n : ℕ, ∃ d : ℂ, fibreSum e D F s (fun x => (b x : ℂ)^n) =ᵐ[μ] fun _ => d) :
    ∃ r : ℝ, Contributes μ e D F (s ∩ b ⁻¹' {r}) := by
  choose d f using q
  have k := Eventually.and h.finite (ae_all_iff.mpr f)
  obtain ⟨y,⟨m,v⟩,n⟩ := some_fibre h c _ k
  obtain ⟨r,t⟩ := atom_exists b m n
  let l := fibreSum e D F s ((b ⁻¹' {r}).indicator (fun _ => 1))
  have e₁ : ∀ᵐ z ∂μ, l z = l y := by
    filter_upwards [k] with z u
    exact scalar_interpolation u.1 m (fun j => (u.2 j).trans (v j).symm) r
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  refine ⟨r,φ.test,?_⟩
  have u := restrict_push h (a.measurable (measurableSet_singleton r)) φ.test
  have j : (∫ z, φ.test.val z • l z ∂μ) = l y := by
    rw [integral_congr_ae (g := fun z => φ.test.val z • l y)
      (e₁.mono fun _ eq => congrArg (_ • ·) eq),integral_smul_const,φ.mass,one_smul]
  exact fun z => t ((u.trans j).symm.trans (by rw [z,ofReal_zero]))

end QINilpotent.PaperII.ShortDirectional
