module

public import QINilpotent.PaperI.VariationSegment.Trace

/-! All three first-order arguments of the midpoint defect have a common bound in terms of the unsplit scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V} {s m t : ℝ} {S : Set ℝ} {u : ℝ → V} {ε K : ℝ}

theorem Control.halves (h : Control S K ε a u) (cv : Convex ℝ S) (st : Short S s t) :
    ‖(t-midpoint ℝ s t) • a‖ ≤ K * scale s t ∧
    ‖u (midpoint ℝ s t) - u s‖ ≤ K * scale s t ∧ ‖u t - u (midpoint ℝ s t)‖ ≤ K * scale s t := by
  obtain ⟨hl,hr⟩ := st.halves cv
  have he := half_le_self (dist_nonneg (x := s) (y := t))
  have small := (right_dist s t).le.trans he
  refine ⟨?_,(h.holder hl).trans (mul_le_mul_of_nonneg_left
    (scale_mono ((left_dist s t).le.trans he)) h.nonneg),
    (h.holder hr).trans (mul_le_mul_of_nonneg_left (scale_mono small) h.nonneg)⟩
  rw [norm_smul,← dist_eq_norm_sub,dist_comm,mul_comm]
  exact mul_le_mul h.speed (small.trans (dist_le_scale st.small)) dist_nonneg h.nonneg

theorem Controlled.halves {E : Type*} [NormedAddCommGroup E] {g : ℝ → ℝ → E}
    (h : Controlled S g K) (hk : 0 ≤ K) (cv : Convex ℝ S) (st : Short S s t) :
    ‖g s (midpoint ℝ s t)‖ ≤ K * scale s t ^ 2 ∧
    ‖g (midpoint ℝ s t) t‖ ≤ K * scale s t ^ 2 := by
  obtain ⟨hl,hr⟩ := st.halves cv
  have he := half_le_self (dist_nonneg (x := s) (y := t))
  exact ⟨(h hl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_nonneg _ _)
    (scale_mono ((left_dist s t).le.trans he)) _) hk),
    (h hr).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_nonneg _ _)
      (scale_mono ((right_dist s t).le.trans he)) _) hk)⟩

end QINilpotent.PaperI.Geometry.Variation
