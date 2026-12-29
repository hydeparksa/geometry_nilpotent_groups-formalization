module

public import QINilpotent.PaperI.ListLevel.Absorb

/-! A local L² bound for the excess over a level is enough for all moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y H Z : Ω → ℝ} {a b C : ℝ} {p : ℝ≥0∞}

variable [IsProbabilityMeasure μ]

/-- At level t the input outside the indicated event can be discarded. -/
def Local (μ : Measure Ω) (C : ℝ) (H X Y : Ω → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (∫ ω, max (H ω - t) 0 ^ 2 ∂μ) ≤
    C ^ 2 * ∫ ω in {ω | t < H ω + Y ω}, X ω ^ 2 ∂μ

theorem level_point (ha : 0 < a) {x t : ℝ} (hx : 0 ≤ x) (h : t < x) :
    x ^ 2 ≤ (1+a) ^ 2 * max (x - t / stretch a) 0 ^ 2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ hx
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  have e : (1+a) * (t / stretch a) = t * a := by
    rw [stretch]
    field_simp
    ring
  rw [mul_sub,e]
  nlinarith

theorem Local.layers (h : Local μ C H X Y) (m : HasMoments μ H) (nn : ∀ ω, 0 ≤ H ω)
    (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) :
    (∫ ω in {ω | t < H ω}, H ω ^ 2 ∂μ) ≤
      ((1+a)*C) ^ 2 * ∫ ω in {ω | t < stretch a * (H ω + Y ω)}, X ω ^ 2 ∂μ := by
  let u := t / stretch a
  let F (ω : Ω) := max (H ω - u) 0
  have mf : HasMoments μ F := fun _ hq =>
    ((m.sub (HasMoments.const u)) _ hq).sup MemLp.zero
  have eq : {ω | t < stretch a * (H ω + Y ω)} = {ω | u < H ω + Y ω} := by
    ext ω
    exact (div_lt_iff₀' (stretch_pos ha)).symm
  rw [eq,mul_pow,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h u (div_nonneg ht (stretch_pos ha).le))
    (sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s := {ω | t < H ω}) mf.sq.integrable
      (Eventually.of_forall fun _ => sq_nonneg _)) (sq_nonneg _))
  rw [← integral_const_mul]
  apply integral_mono_ae m.sq.integrable.integrableOn
    ((mf.sq.integrable.const_mul _).integrableOn)
  filter_upwards [ae_restrict_mem₀ (nullMeasurableSet_lt
    (aemeasurable_const (b := t)) m.meas.aemeasurable)] with ω ho
  exact level_point ha (nn ω) ho

theorem Local.two (h : Local μ C H X Y) (m : HasMoments μ H) (x : HasMoments μ X)
    (nn : ∀ ω, 0 ≤ H ω) (hc : 0 ≤ C) :
    lpNorm H 2 μ ≤ C * lpNorm X 2 μ := by
  have e := h 0 le_rfl
  simp_rw [sub_zero,fun ω => max_eq_left (nn ω)] at e
  rw [← sq_le_sq₀ lpNorm_nonneg (mul_nonneg hc lpNorm_nonneg : 0 ≤ C * lpNorm X 2 μ),
    mul_pow,lp_to_square m,lp_to_square x]
  exact e.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral x.sq.integrable
    (Eventually.of_forall fun _ => sq_nonneg _)) (sq_nonneg _))

end QINilpotent.PaperI.Transfer
