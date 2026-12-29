module

public import QINilpotent.PaperI.ThresholdWalk.Stops

/-! There is a single axis walk with every point as an ordinary subsequential limit. Its lengths necessarily have divergent sum. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold

namespace Walk
variable {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (hd : ¬Summable b)
open TopologicalSpace

def Visits (a : ℕ → ℝ) (d : ℕ → Bool × Bool) :=
  ∀ x : ℝ × ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => walk a d (φ n)) atTop (𝓝 x)

include hb hd in
theorem dense : ∃ (a : ℕ → ℝ) (d : ℕ → Bool × Bool), (∀ i, 0 ≤ a i ∧ a i ≤ b i) ∧
    Visits a d := by
  let X := denseSeq (ℝ × ℝ)
  let x := fun n : ℕ => if n = 0 then (0 : ℝ × ℝ) else X (Nat.unpair (n-1)).1
  obtain ⟨a,d,k,ha,hk,eq⟩ := stops hb hd x (by simp [x])
  refine ⟨a,d,ha,fun z => MapClusterPt.tendsto_subseq
    (u := walk a d) (mapClusterPt_iff_frequently.mpr fun s hs => frequently_atTop.mpr ?_)⟩
  intro N
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨j,hj⟩ := (denseRange_denseSeq _).exists_dist_lt z hε
  refine ⟨k (Nat.pair j N+1), (Nat.right_le_pair j N).trans
    ((Nat.le_succ _).trans (hk.id_le _)),?_⟩
  rw [eq]
  simp only [x,Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,Nat.add_sub_cancel,
    Nat.unpair_pair]
  exact he (Metric.mem_ball.mpr (by rw [dist_comm]; exact hj))

theorem nonsummable {a : ℕ → ℝ} {d : ℕ → Bool × Bool} (ha : ∀ i, 0 ≤ a i)
    (h : Visits a d) : ¬Summable a := by
  intro sm
  let u := ∑' i, a i
  have bound (n) : ‖walk a d n‖ ≤ u := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul,axis_norm,mul_one,Real.norm_of_nonneg (ha _)]
    exact sm.sum_le_tsum _ (fun i _ => ha i)
  obtain ⟨φ,_,ht⟩ := h (u+1,0)
  have he := le_of_tendsto ht.norm (Eventually.of_forall fun n => bound (φ n))
  rw [Prod.norm_def] at he
  have k := (le_max_left _ _).trans he
  rw [Real.norm_eq_abs] at k
  linarith [le_abs_self (u+1)]

end Walk

end Threshold

end QINilpotent.PaperI
