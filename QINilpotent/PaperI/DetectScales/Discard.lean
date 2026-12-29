module

public import QINilpotent.PaperI.DetectScales.Compare

/-! The contribution outside a measurable good set to a scalar moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} {B C R h a : ℝ} {S : Set Ω}

theorem discard_bound {f : Ω → ℝ} (hS : MeasurableSet S) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (all : ∀ ω, |f ω| ≤ B) (good : ∀ ω ∈ S, |f ω| ≤ C) (hp : 1 ≤ p) (ht : p ≠ ∞) :
    lpNorm f p μ ≤ C + B * μ.real Sᶜ ^ p.toReal⁻¹ := by
  have hn := (zero_lt_one.trans_le hp).ne'
  let u := fun _ : Ω => C
  let v := Sᶜ.indicator (fun _ => B)
  have hu : MemLp u p μ := memLp_const _
  have hv : MemLp v p μ := MemLp.indicator hS.compl.nullMeasurableSet (memLp_const _)
  have ev : lpNorm v p μ = B * μ.real Sᶜ ^ p.toReal⁻¹ := by
    unfold v
    rw [← toReal_eLpNorm,eLpNorm_indicator_const hS.compl.nullMeasurableSet hn ht,
      ENNReal.toReal_mul,← ENNReal.toReal_rpow,one_div,toReal_eNorm,Real.norm_of_nonneg hB]
    rfl
  refine (lpNorm_mono_real (hu.add hv) ?_).trans ((lpNorm_add_le hu hp).trans_eq ?_)
  · intro ω
    rw [Real.norm_eq_abs,Pi.add_apply]
    by_cases hw : ω ∈ S
    · simpa [u,v,hw] using good ω hw
    · simpa [u,v,hw] using (all ω).trans (le_add_of_nonneg_left hC)
  · unfold u
    rw [ev,lpNorm_const' hn ht,Real.norm_of_nonneg hC,probReal_univ,Real.one_rpow,mul_one]

omit [IsProbabilityMeasure μ] in
theorem discard_tail (hR : 1 ≤ R) (ha : h ≤ a) (hp : 0 < p.toReal)
    (small : μ.real Sᶜ ≤ Real.exp (-(R^a))) :
    R * μ.real Sᶜ ^ p.toReal⁻¹ ≤ p.toReal * R^(1-h) := by
  have hr := zero_lt_one.trans_le hR
  have hh := Real.rpow_le_rpow measureReal_nonneg small (inv_pos.mpr hp).le
  rw [← Real.exp_mul,neg_mul,Real.exp_neg] at hh
  refine (mul_le_mul_of_nonneg_left hh hr.le).trans ?_
  rw [Real.rpow_sub hr,Real.rpow_one,← div_eq_mul_inv,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm p.toReal R,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [← div_le_iff₀' hp,div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hR ha)
    (inv_pos.mpr hp).le).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

end QINilpotent.PaperI.Geometry
