module

public import QINilpotent.PaperI.VariationSewing.Theorem

/-! The preliminary bound may depend on the curve and the error parameter. Homogeneity gives quadratic decay on short intervals. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G E : Type*} [Group G] [MetricSpace G] [LocallyCompactSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Dilations G)
    {k : ℕ} {S : Set ℝ} {K : ℝ} {r : ℝ → ℝ → G} {p : G → E}

theorem crude (hp : Continuous p) (e0 : p 1 = 0)
    (sc : ∀ a : ℝ, 0 < a → ∀ g, p (D.δ a g) = (a^k) • p g)
    (hk : 2 ≤ k) (bd : ∀ s t, dist 1 (r s t) ≤ K * dist s t) (ε : ℝ) :
    ∃ B, Controlled S (fun s t => ε⁻¹ • p (r s t)) B := by
  obtain ⟨C,hC⟩ := (compact_ball_one D K).exists_bound_of_continuousOn hp.continuousOn
  have B : 0 ≤ K := by simpa using (dist_nonneg.trans (bd 0 1))
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 1 (mem_closedBall_self B))
  refine ⟨‖ε⁻¹‖ * C,?_⟩
  apply Controlled.of_quadratic (by positivity)
  intro s t st
  rw [norm_smul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rcases dist_nonneg (x := s) (y := t) |>.eq_or_lt with he|hd
  · have z := bd s t
    rw [← he,mul_zero,dist_le_zero] at z
    rw [← z,e0,norm_zero]
    positivity
  have small := D.scale (inv_pos.mpr hd) 1 (r s t)
  rw [map_one] at small
  have u := hC (D.δ (dist s t)⁻¹ (r s t)) (by
    rw [mem_closedBall,dist_comm,small,inv_mul_le_iff₀ hd,mul_comm]
    exact bd _ _)
  rw [sc _ (inv_pos.mpr hd),norm_smul,Real.norm_of_nonneg (by positivity),
    inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm] at u
  exact u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le st.small hk) hc)

end QINilpotent.PaperI.Geometry.Variation
