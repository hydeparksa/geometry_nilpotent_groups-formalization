module

public import QINilpotent.PaperI.ThresholdPair.Series

/-! The finite dyadic sum. The last term bounds the stopping error when the primitive is controlled on the scale of the cut. -/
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

noncomputable def radius (j : ℕ) := max (1:ℝ) j
noncomputable def budget (w : ℝ → ℝ) (j : ℕ) :=
  1 + ∑ n ∈ Finset.range (Nat.log 2 j + 1), dyad w w n

theorem radius_one (j : ℕ) : 1 ≤ radius j := le_max_left _ _

theorem radius_dyadic (j : ℕ) : radius j ≤ 2*(2:ℝ)^(Nat.log 2 j) := by
  apply max_le
  · linarith [one_le_two (Nat.log 2 j)]
  rw [← pow_succ']
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j).le

theorem budget_one (hw : Envelope w) (j : ℕ) : 1 ≤ budget w j :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => (dyad_pos hw hw n).le)

include hS hw hz hu hv in
theorem finite_difference (M : Space S) (n : ℕ) :
    ‖score e S Y u (M.P v) n - score e S Y u (M.P v) 0‖ ≤
      5*a*b * ∑ i ∈ Finset.range n, dyad w z i := by
  rw [← Finset.sum_range_sub,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => leap hS hw hz hu hv M i)

include hS hw hu in
theorem finite_bound (hv : Growth e S Y v w b) {p : E} (d : S.HasD e Y p (M.P u))
    (j : ℕ) {k : ℝ} (hk : 0 ≤ k) (p_bound : ‖p‖ ≤ k*w (radius j)) :
    ‖⟪p,v⟫‖ ≤ (a*w 1*‖v‖ + 5*a*b + (2*a+2*k)*b) * budget w j := by
  let n := Nat.log 2 j
  have ha := hu.nonneg hw
  have hb := hv.nonneg hw
  have ww := hw.pos le_rfl
  have hp : ‖p‖ ≤ 2*k*w (2^n) := by
    refine p_bound.trans ?_
    have le := (hw.le (radius_one j) (radius_dyadic j)).trans (hw.twice (one_le_two n))
    exact (mul_le_mul_of_nonneg_left le hk).trans_eq (by ring)
  let A := score e S Y u (M.P v)
  have init : ‖A 0‖ ≤ a*w 1*‖v‖ := by
    rw [show A 0 = ⟪approx e S Y u (2^0), M.P v⟫ from rfl,pow_zero,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hu.bound le_rfl) (proj_norm M v) (norm_nonneg _) (by positivity))
  let t := ∑ i ∈ Finset.range n, dyad w w i
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => (dyad_pos hw hw i).le
  have hn := (dyad_pos hw hw n).le
  have bd : budget w j = 1 + (t + dyad w w n) := by rw [budget,Finset.sum_range_succ]
  have eq : ⟪p,v⟫ = A 0 + (A n-A 0) - (A n-⟪p,v⟫) := by abel
  have rem := remainder hS hw hu hv d n hp
  have diff := finite_difference hS hw hw hu hv M n
  rw [eq,add_mul,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact init.trans (le_mul_of_one_le_right (by positivity) (budget_one hw _))
  · exact diff.trans (mul_le_mul_of_nonneg_left (show t ≤ budget w j by linarith) (by positivity))
  exact rem.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Threshold

end QINilpotent.PaperI
