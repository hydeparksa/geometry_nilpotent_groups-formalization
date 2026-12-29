module

public import QINilpotent.PaperII.ShortArea.Norm

/-! Paper II §16, short:push. Signed fibre sums against test functions, including weights that are only integrable after multiplication by the Jacobian. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Fibres Crossing Area
open Complex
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
    {s W U : Set G} {a : ℝ}
    {K₀ : Set G} {r b : G → ℝ}
    {b' : G → ℂ}

namespace AreaMap
variable (h : AreaMap H μ F s)
include h

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [SecondCountableTopology G]
    [IsIsometricSMul G G] [IsHaarMeasure μ] in
theorem pull {A : Type*} [NormedAddCommGroup A] {f : G → A}
    (cp : IsCompact K₀) (t : LocallyIntegrable f (μ.restrict s)) :
    IntegrableOn f (s ∩ F ⁻¹' K₀) μ := by
  have k := h.growth.compact D h.lip.continuous cp
  rw [IntegrableOn,inter_comm,← Measure.restrict_restrict k.measurableSet]
  exact t.integrableOn_isCompact k

theorem local_weight (m : AEStronglyMeasurable b' μ)
    (t : LocallyIntegrable (fun x => signed e D F x • b' x) (μ.restrict s)) :
    LocallyIntegrable (fibreSum e D F s b') μ :=
  locallyIntegrable_iff.mpr fun _ cp => (h.on_compact cp m (h.pull cp t)).1

theorem push (m : AEStronglyMeasurable b' μ)
    (t : LocallyIntegrable (fun x => signed e D F x • b' x) (μ.restrict s))
    {φ : G → ℝ} (cp : HasCompactSupport φ) (c : Continuous φ) :
    (∫ y, φ y • fibreSum e D F s b' y ∂μ) =
      ∫ x in s, φ (F x) • signed e D F x • b' x ∂μ := by
  let a := fun x => φ (F x) • b' x
  have ma : AEStronglyMeasurable a μ := (c.comp h.lip.continuous).aestronglyMeasurable.smul m
  have ta : LocallyIntegrable (fun x => signed e D F x • a x) (μ.restrict s) := by
    simpa only [a,smul_comm (signed e D F _),Function.comp_apply] using!
      t.continuous_smul (c.comp h.lip.continuous)
  have hc : IsCompact (tsupport φ) := cp
  have k := h.growth.compact D h.lip.continuous hc
  have eq : fibreSum e D F s a =ᵐ[μ] fun y => φ y • fibreSum e D F s b' y := by
    filter_upwards [h.finite] with y hy
    let : Fintype (preimages F s y) := hy.fintype
    simp only [fibreSum,Area.total,tsum_fintype,Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [a]
    rw [show F x.val = y from x.property.2,smul_comm]
  have z := (h.on_compact hc ma (h.pull hc ta)).2
  rw [setIntegral_congr_ae hc.measurableSet (eq.mono fun _ b _ => b),inter_comm,
    ← Measure.restrict_restrict k.measurableSet] at z
  have n (x) (hx : x ∉ tsupport φ) : φ x = 0 := by
    by_contra v
    exact hx (subset_closure v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ)
      (fun x hx => by rw [n x hx,zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := F ⁻¹' tsupport φ)
      (fun x hx => by dsimp only [a];rw [n _ hx,zero_smul,smul_zero])] at z
  simpa only [a,smul_comm (signed e D F _)] using z.symm

end AreaMap

end QINilpotent.PaperII.Short
