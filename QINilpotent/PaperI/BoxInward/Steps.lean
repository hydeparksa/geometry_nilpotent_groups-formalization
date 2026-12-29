module

public import QINilpotent.PaperI.BoxInward.Uniform

/-! Comparison within one approximating ball propagates the increment bound inwards. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {u : G → V} {x y : G} {r b E : ℝ}
    {B K ρ : ℝ} {m j : ℕ}

theorem ball_steps (hp : 0 < ρ) (hB : 0 < B) (hK : 0 < K)
    (base : ∀ {y : G}, dist 1 y ≤ ρ → ‖u (x*y) - u x‖ ≤ B)
    (fit : ∀ l : ℕ, BallFit P u x (ρ * (1/64)^l) (K * (1/16)^l))
    (hy : dist 1 y ≤ ρ * (1/64)^j) :
    ‖u (x*y) - u x‖ ≤ (B+22*K) * (1/16)^j := by
  induction j generalizing y with
  | zero =>
    rw [pow_zero,mul_one] at hy ⊢
    exact (base hy).trans (by linarith)
  | succ j ih =>
    have hb : (0:ℝ) < 1/64 := by norm_num
    have r : 0 ≤ ρ * (1/64)^j := by positivity
    have hy' : dist 1 y ≤ 1/64 * (ρ * (1/64)^j) := by
      rw [pow_succ] at hy
      exact hy.trans_eq (by ring)
    have small := D.scale (inv_pos.mpr hb) 1 y
    rw [map_one] at small
    have h := ih (small.le.trans ((inv_mul_le_iff₀ hb).mpr hy'))
    have l := (fit j).compare hb
      (hy'.trans (mul_le_of_le_one_left r (by norm_num))) hy'
    refine l.trans ((add_le_add (mul_le_mul_of_nonneg_left h hb.le) le_rfl).trans ?_)
    rw [pow_succ]
    linarith only [show 0 ≤ B * (1/16)^j by positivity,show 0 ≤ K * (1/16)^j by positivity]

end QINilpotent.PaperI.Geometry
