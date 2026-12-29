module

public import QINilpotent.PaperI.BoxNets.Theorem

/-! The box radius puts the smallest side at the chord length. Both admissibility inequalities are valid already at length one. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {R t κ σ : ℝ} {a : ℚ}

noncomputable def height (R : ℝ) := R ^ (2/3:ℝ)

noncomputable def chordRadius (a : ℚ) (R t : ℝ) := R / t^((a:ℝ)-1/2)

theorem chord_side (ht : 0 < t) (R : ℝ) (a : ℚ) :
    side (chordRadius a R t) t a = R := by
  rw [side,chordRadius,div_mul_cancel₀ _ (by positivity)]

theorem chord_window (hκ : 0 < κ) (hk : κ ≤ 1/5) (ha : a ∈ Icc (1/2 : ℚ) 1)
    (hR : 1 ≤ R) (ht : 1 ≤ t) (htR : t ≤ R^(κ/8)) :
    BoxRange κ (height R) t (chordRadius a R t) 0 := by
  have hr := zero_lt_one.trans_le hR
  have hp := zero_lt_one.trans_le ht
  have h₀ : (1/2:ℝ) ≤ a := by simpa using (Rat.cast_le (K := ℝ)).mpr ha.1
  have h₁ : (a:ℝ) ≤ 1 := by exact_mod_cast ha.2
  have hd := sub_nonneg.mpr h₀
  refine ⟨hκ,Real.one_le_rpow hR (by norm_num),ht,?_,?_,by rw [zero_mul]; positivity⟩
  · rw [chordRadius,le_div_iff₀ (by positivity),height,mul_assoc,← Real.rpow_add hp]
    have h := Real.rpow_le_rpow hp.le htR (by positivity : 0 ≤ 1/κ+((a:ℝ)-1/2))
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [← Real.rpow_mul hr.le,← Real.rpow_add hr]
    refine (Real.rpow_le_rpow_of_exponent_le hR ?_).trans_eq (Real.rpow_one R)
    rw [mul_add,show κ/8*(1/κ) = 1/8 by field_simp]
    nlinarith
  · have le : chordRadius a R t ≤ R := div_le_self hr.le (Real.one_le_rpow ht hd)
    refine (mul_le_mul le (pow_le_pow_left₀ hp.le htR 4) (by positivity) hr.le).trans ?_
    rw [height,← Real.rpow_natCast (R ^ (κ/8)) 4,← Real.rpow_mul hr.le,
      ← Real.rpow_natCast (R ^ (2/3:ℝ)) 2,← Real.rpow_mul hr.le]
    rw [mul_comm R,← Real.rpow_add_one hr.ne']
    apply Real.rpow_le_rpow_of_exponent_le hR
    norm_num
    linarith

end QINilpotent.PaperI.Geometry
