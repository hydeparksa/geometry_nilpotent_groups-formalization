module

public import QINilpotent.PaperI.VariationSewing.Improve

/-! Iteration removes the individual constant. Only the bound on the defect remains. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {s t a b d : ℝ}
variable {S : Set ℝ}
variable {E : Type*} [NormedAddCommGroup E] {g : ℝ → ℝ → E} {C K : ℝ}

noncomputable def sewing (C : ℝ) := C / (1 - ratio)

theorem sewing_pos (h : 0 < C) : 0 < sewing C := div_pos h (sub_pos.mpr ratio_lt)

theorem sewing_eq (C : ℝ) : ratio * sewing C + C = sewing C := by
  have he : 1 - ratio ≠ 0 := (sub_pos.mpr ratio_lt).ne'
  unfold sewing
  field_simp
  ring

theorem Controlled.uniform (h : Controlled S g K) (cv : Convex ℝ S) (bd : DefectBound S g C) :
    Controlled S g (sewing C) := by
  have it (n : ℕ) : Controlled S g (sewing C + ratio^n * (K - sewing C)) := by
    induction n with
    | zero =>
      rw [pow_zero,one_mul,add_sub_cancel]
      intro a b st
      exact h st
    | succ n ih =>
      have he : sewing C + ratio^(n+1)*(K - sewing C) =
          ratio * (sewing C + ratio^n * (K - sewing C)) + C := by
        rw [pow_succ]
        linarith only [sewing_eq C]
      rw [he]
      intro a b st
      exact ih.improve cv bd st
  intro s t st
  have lim := (((tendsto_pow_atTop_nhds_zero_of_lt_one ratio_nonneg ratio_lt).mul_const
    (K - sewing C)).const_add (sewing C)).mul_const (scale s t^2)
  rw [zero_mul,add_zero] at lim
  exact ge_of_tendsto lim (Eventually.of_forall fun n => it n st)

end QINilpotent.PaperI.Geometry.Variation
