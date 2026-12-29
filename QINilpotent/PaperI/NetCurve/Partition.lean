module

public import QINilpotent.PaperI.NetCurve.Step

/-! Summing over equal increments balances the first-layer error against the quadratic higher layers. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

theorem partition_error {E : Type*} [PseudoMetricSpace E] {q : ℝ → E} {B ε : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist s t ≤ 1/2 →
      dist (q t) (q s) ≤ B * (ε + dist s t ^ 2)) {n : ℕ} (hn : 2 ≤ n) :
    dist (q 1) (q 0) ≤ B * ((n:ℝ) * ε + (n:ℝ)⁻¹) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  let t (j : ℕ) := (j:ℝ) / n
  have mem (j : ℕ) (hj : j ≤ n) : t j ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by positivity) hn₀.le,(div_le_one hn₀).mpr (by exact_mod_cast hj)⟩
  have he (j : ℕ) : dist (t j) (t (j+1)) = (n:ℝ)⁻¹ := by
    rw [dist_comm,Real.dist_eq]
    dsimp only [t]
    rw [← sub_div,Nat.cast_succ,add_sub_cancel_left,one_div,abs_of_pos (by positivity)]
  have sum (j : ℕ) (hj : j ≤ n) :
      dist (q (t j)) (q 0) ≤ j * (B * (ε + ((n:ℝ)⁻¹)^2)) := by
    induction j with
    | zero => simp [t]
    | succ j ih =>
      have hj' : j ≤ n := by omega
      have step := h _ (mem j hj') _ (mem (j+1) hj) (by
        rw [he,← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hn')
      rw [he] at step
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((j:ℝ)*_)]
      exact (dist_triangle _ (q (t j)) _).trans (add_le_add step (ih hj'))
  have b := sum n le_rfl
  rw [show t n = 1 from div_self hn₀.ne'] at b
  refine b.trans (le_of_eq ?_)
  field_simp

end QINilpotent.PaperI.Geometry
