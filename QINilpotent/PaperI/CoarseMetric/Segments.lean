module

public import QINilpotent.PaperI.GradedComparison.Surjective

/-! The elementary subdivision property of a length metric, used to compare metric balls with word balls. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory Metric
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]

def Subdivision (G : Type*) [MetricSpace G] := ∀ x y : G, ∀ r s : ℝ,
  0 < r → 0 < s → dist x y < r+s → ∃ z, dist x z ≤ r ∧ dist z y < s

theorem word_one (x y : G) (r : ℝ) : x⁻¹*y ∈ closedBall (1 : G) r ↔ dist x y ≤ r := by
  rw [mem_closedBall,dist_comm,← dist_mul_left x 1,mul_inv_cancel_left,mul_one]

theorem Subdivision.word (h : Subdivision G) (x y : G) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (hxy : dist x y < (n : ℝ) * r) : x⁻¹*y ∈ (closedBall (1:G) r)^n := by
  induction n generalizing x y with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hxy
    exact (not_lt.mpr dist_nonneg hxy).elim
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm] at hxy
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero,zero_mul,add_zero] at hxy
      simpa only [zero_add,pow_one] using (word_one x y r).mpr hxy.le
    obtain ⟨z,hz,hy⟩ := h x y _ _ hr (by positivity) hxy
    rw [pow_succ']
    simpa only [mul_assoc,mul_inv_cancel_left] using
      Set.mul_mem_mul ((word_one x z r).mpr hz) (ih z y hy)

theorem word_dist {x y : G} {r : ℝ} {n : ℕ} (h : x⁻¹*y ∈ (closedBall (1:G) r)^n) :
    dist x y ≤ (n:ℝ) * r := by
  have hh (g k : G) : dist 1 (g*k) ≤ dist 1 g + dist 1 k :=
    (dist_triangle _ g _).trans (by rw [← dist_mul_left g 1 k,mul_one])
  have le := ball_bound (a := fun g : G => dist 1 g) (dist_self _) hh
    (B := closedBall 1 r) (M := r) (fun g hg => by rw [dist_comm]; exact mem_closedBall.mp hg)
    n _ h
  rwa [← dist_mul_left x 1,mul_inv_cancel_left,mul_one,mul_comm r] at le

end QINilpotent.PaperI.Scaling
