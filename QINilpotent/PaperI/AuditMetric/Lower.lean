module

public import QINilpotent.PaperI.AuditMetric.Subdivision

/-! Every compatible left invariant length distance dominates the polygon metric. Small distances are handled by taking integer powers up to a fixed neighbourhood. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Paths
open Module Set
open Geometry PaperII.Weak Metric Filter Topology Scaling
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L)

theorem dist_power (x : G) (n : ℕ) : dist 1 (x^n) ≤ (n:ℝ) * dist 1 x :=
  word_dist (by
    rw [inv_one,one_mul]
    exact Set.pow_mem_pow (mem_closedBall.mpr (dist_comm _ _).le))

theorem lower (h : Subdivision G) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y, length e (x⁻¹*y) ≤ B * dist x y := by
  obtain ⟨δ,hδ,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.exp.symm.continuous.continuousAt (x := 1) |>.preimage_mem_nhds
      (closedBall_mem_nhds _ zero_lt_one))
  have small : ∀ g ∈ closedBall (1:G) δ, ‖e.exp.symm g‖ ≤ 1 := by
    intro g hg
    have d := mem_closedBall.mp (sub hg)
    rwa [e.exp.symm_apply_eq.mpr e.zero.symm,dist_zero_right] at d
  refine ⟨2/δ,by positivity,fun x y => ?_⟩
  rcases eq_or_ne x y with rfl|hne
  · simp
  have hp := dist_pos.mpr hne
  by_cases hxy : dist x y ≤ δ
  · let n := ⌊δ / dist x y⌋₊
    have hn : 1 ≤ n := (Nat.one_le_floor_iff _).mpr ((one_le_div hp).mpr hxy)
    have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have h₂ : (n:ℝ) * dist x y ≤ δ :=
      (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
    have h₃ : δ < ((n:ℝ) + 1) * dist x y :=
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    have h₄ : (x⁻¹*y)^n ∈ closedBall (1:G) δ := by
      rw [mem_closedBall,dist_comm]
      apply (dist_power _ _).trans
      simpa only [← dist_mul_left x 1 (x⁻¹*y),mul_one,mul_inv_cancel_left] using h₂
    have h₅ := small _ h₄
    rw [← e.exp.apply_symm_apply (x⁻¹*y),e.nat_pow,e.exp.symm_apply_apply,norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at h₅
    refine (length_log e _).trans ?_
    have h₆ : δ ≤ 2 * (n:ℝ) * dist x y := h₃.le.trans
      (mul_le_mul_of_nonneg_right (by linarith) hp.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    calc
      _ ≤ ‖e.exp.symm (x⁻¹*y)‖ * (2 * (n:ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left h₆ (norm_nonneg _)
      _ = 2 * dist x y * ((n:ℝ) * ‖e.exp.symm (x⁻¹*y)‖) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h₅
  · let n := ⌊dist x y / δ⌋₊
    have h₁ : (n:ℝ) * δ ≤ dist x y := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
    have h₂ : dist x y < ((n+1:ℕ):ℝ) * δ := by
      rw [Nat.cast_add,Nat.cast_one]
      exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
    have h₃ := ball_bound (length_one e) (length_mul e)
      (fun g hg => (length_log e _).trans (small g hg)) _ _ (h.word x y hδ _ h₂)
    refine h₃.trans ?_
    rw [one_mul,div_mul_eq_mul_div,le_div_iff₀ hδ,Nat.cast_add,Nat.cast_one]
    linarith

end QINilpotent.PaperI.Examples.Paths
