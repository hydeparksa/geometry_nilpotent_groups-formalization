module

public import QINilpotent.PaperI.WordReadings.Fields
public import QINilpotent.PaperI.Residual.Fixed

/-! The set of endpoints of words of length at most one is relatively compact. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]

theorem word_powers {B : Set G}
    (b : ∀ w, wordCost w ≤ 1 → wordPoint H w ∈ B) (n : ℕ) (hn : 1 ≤ n) (w : List V)
    (hw : wordCost w ≤ n) : wordPoint H w ∈ B ^ n := by
  induction n, hn using Nat.le_induction generalizing w with
  | base =>
    rw [pow_one]
    exact b _ (by simpa using hw)
  | succ n hn ih =>
    rw [Nat.cast_succ] at hw
    obtain ⟨a,c,h,l,k⟩ := divide_at H w (min (wordCost w) n)
      (le_min (cost_nonneg w) (by positivity)) (min_le_left _ _)
    rw [pow_succ,h.point]
    apply Set.mul_mem_mul (ih a (l.le.trans (min_le_right _ _)))
    apply b
    rw [k]
    rcases min_choice (wordCost w) (n : ℝ) with h | h <;> rw [h] <;> linarith

theorem word_compact :
    ∃ B : Set G, IsCompact B ∧ ∀ n : ℕ, 1 ≤ n → ∀ w, wordCost w ≤ n → wordPoint H w ∈ B^n := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have := proper D
  obtain ⟨C,hC⟩ := lift_bound H.horizontal
  refine ⟨_,isCompact_closedBall (1 : G) C,word_powers H (fun w h => ?_)⟩
  rw [Metric.mem_closedBall,dist_comm]
  exact (word_bound H hC w).trans (mul_le_of_le_one_right C.coe_nonneg h)

end QINilpotent.PaperI.Geometry
