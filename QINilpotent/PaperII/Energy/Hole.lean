module

public import QINilpotent.PaperII.Energy.Iteration

/-! Hole filling between radii one and two. Passing to the midpoint
of the remaining interval halves the previous bound. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff



theorem hole_filling {I : ℝ → ℝ} {D : ℝ}
    (hn : ∀ s, 0 ≤ I s) (hm : ∀ s ≤ 2, I s ≤ I 2)
    (h : ∀ s t : ℝ, 1 ≤ s → s < t → t ≤ 2 →
      I s ≤ I t / 8 + D / (t-s)^2) : I 1 ≤ 8 * D := by
  have iter (n : ℕ) (s : ℝ) (hs : 1 ≤ s) (hu : s < 2) :
      (2-s)^2 * I s ≤ 8 * D + (1/2)^n * (I 2 - 8*D) := by
    induction n generalizing s with
    | zero =>
      rw [pow_zero,one_mul,add_sub_cancel]
      have a : (2-s)^2 ≤ 1 := by nlinarith
      exact (mul_le_of_le_one_left (hn _) a).trans
        (hm s hu.le)
    | succ n ih =>
      let t := (s+2)/2
      have st : s < t := by unfold t; linarith
      have ut : t < 2 := by unfold t; linarith
      calc
        _ ≤ (2-s)^2 * (I t / 8 + D / (t-s)^2) :=
          mul_le_mul_of_nonneg_left (h s t hs st ut.le) (sq_nonneg _)
        _ = (2-t)^2 * I t / 2 + 4*D := by
          have p := sub_pos.mpr st
          field_simp
          unfold t
          ring
        _ ≤ (8 * D + (1/2)^n * (I 2 - 8*D)) / 2 + 4*D := by
          gcongr; exact ih _ (hs.trans st.le) ut
        _ = _ := by rw [pow_succ]; ring
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_const (I 2 - 8*D)).const_add (8*D)
  simpa only [show (2 : ℝ)-1 = 1 from by norm_num,one_pow,one_mul,zero_mul,add_zero] using ge_of_tendsto lim (Eventually.of_forall fun n => iter n 1 le_rfl (by norm_num))

end QINilpotent.PaperII.Energy
