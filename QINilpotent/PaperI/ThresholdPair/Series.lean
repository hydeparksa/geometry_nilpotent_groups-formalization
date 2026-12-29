module

public import QINilpotent.PaperI.ThresholdPair.OneFlow
public import Mathlib.Analysis.Normed.Group.Tannery

/-! At each fixed cut the series of consecutive dyadic pairings telescopes to the cut primitive. Both the finite remainder and the infinite one use the same estimate. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
variable {w z : ℝ → ℝ} {a b r : ℝ} {M : Space S}
variable (hw : Envelope w) (hz : Envelope z) (hu : Growth e S Y u w a)
    (hv : Growth e S Y v z b)
variable (sum : Summable (dyad w z))

noncomputable def score (e : ExpChart G L) (S : Action G E) (Y : L) (u v : E)
    (n : ℕ) := ⟪approx e S Y u (2^n),v⟫

noncomputable def change (e : ExpChart G L) (S : Action G E) (Y : L) (u v : E)
    (n : ℕ) := score e S Y u v (n+1) - score e S Y u v n

noncomputable def limit (e : ExpChart G L) (S : Action G E) (Y : L) (u v : E) :=
  score e S Y u v 0 + ∑' n, change e S Y u v n

include hS hw hz hu hv

theorem leap (M : Space S) (n : ℕ) :
    ‖change e S Y u (M.P v) n‖ ≤ 5*a*b*dyad w z n := by
  rw [change,score,score,Real.norm_eq_abs,pow_succ',← inner_sub_left,← M.symm]
  exact oneflow hS hw hz hu hv M (one_le_two n)

omit hw in
theorem remainder {p : E} (d : S.HasD e Y p (M.P u)) (n : ℕ) {k : ℝ}
    (hk : ‖p‖ ≤ k * w (2^n)) :
    ‖score e S Y u (M.P v) n - ⟪p,v⟫‖ ≤ (2*a+k)*b*dyad w z n := by
  have hr := one_le_two n
  have hb := hv.nonneg hz
  have zz := hz.pos hr
  rw [score,Real.norm_eq_abs,← M.symm]
  refine (stop hS hz hu hv d hr).trans ?_
  exact (mul_le_mul_of_nonneg_right (add_le_add_right hk _) (by positivity)).trans_eq
    (by unfold dyad term; ring)

include sum

theorem limit_sum (M : Space S) : Summable (change e S Y u (M.P v)) :=
  .of_norm_bounded (sum.mul_left (5*a*b)) (leap hS hw hz hu hv M)

theorem score_limit (M : Space S) :
    Tendsto (score e S Y u (M.P v)) atTop (𝓝 (limit e S Y u (M.P v))) := by
  have t := (limit_sum hS hw hz hu hv sum M).hasSum.tendsto_sum_nat
  simp only [change,Finset.sum_range_sub] at t
  simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,
    add_sub_assoc,add_comm,sub_add_cancel,limit,change] using
    (t.add_const (score e S Y u (M.P v) 0))

theorem fixed_cut {p : E} (d : S.HasD e Y p (M.P u)) :
    limit e S Y u (M.P v) = ⟪p,v⟫ := by
  refine tendsto_nhds_unique (score_limit hS hw hz hu hv sum M) ?_
  let k := ‖p‖ / w 1
  have hk (n : ℕ) : ‖p‖ ≤ k * w (2^n) := by
    have pos := hw.pos le_rfl
    have nonneg : 0 ≤ k := div_nonneg (norm_nonneg _) pos.le
    exact (le_of_eq (div_mul_cancel₀ _ pos.ne').symm).trans
      (mul_le_mul_of_nonneg_left (hw.one (one_le_two n)) nonneg)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => remainder hS hz hu hv d n (hk n))
    (by simpa only [mul_zero] using sum.tendsto_atTop_zero.const_mul ((2*a+k)*b))

end Threshold

end QINilpotent.PaperI
