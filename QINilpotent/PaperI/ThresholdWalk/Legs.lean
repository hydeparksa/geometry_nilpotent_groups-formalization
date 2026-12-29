module

public import QINilpotent.PaperI.ThresholdSelection.Theorem

/-! A divergent budget reaches any prescribed point in finitely many axis steps. The first boolean selects the vertical axis and the second reverses the sign. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold

namespace Walk
variable {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (hd : ¬Summable b)

def axis (d : Bool × Bool) : ℝ × ℝ :=
  if d.1 then (0,if d.2 then -1 else 1) else (if d.2 then -1 else 1,0)

theorem axis_norm (d : Bool × Bool) : ‖axis d‖ = 1 := by
  rcases d with ⟨_|_,_|_⟩ <;> simp [axis,Prod.norm_def]

theorem sign (x : ℝ) (v : Bool) :
    |x| • axis (v,decide (x < 0)) = if v then (0,x) else (x,0) := by
  by_cases hx : x < 0
  · cases v <;> simp [axis,hx,abs_of_neg hx]
  cases v <;> simp [axis,hx,abs_of_nonneg (not_lt.mp hx)]

include hb hd

theorem leg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ n : ℕ, m < n ∧ ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ b i) ∧
      ∑ i ∈ Finset.Ico m n, a i = x := by
  have t := (not_summable_iff_tendsto_nat_atTop_of_nonneg hb).mp hd
  obtain ⟨n,hm,hn⟩ := ((eventually_gt_atTop m).and
    (t.eventually (eventually_gt_atTop (x + ∑ i ∈ Finset.range m, b i)))).exists
  let R := ∑ i ∈ Finset.Ico m n, b i
  have hr : x < R := by rw [show R = _ from Finset.sum_Ico_eq_sub b hm.le]; linarith
  have hp := hx.trans_lt hr
  refine ⟨n,hm,fun i => (x/R) * b i,fun i => ⟨mul_nonneg (div_nonneg hx hp.le) (hb i),
    mul_le_of_le_one_left (hb i) ((div_le_one hp).mpr hr.le)⟩,?_⟩
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ _ hp.ne'

theorem arrive (m : ℕ) (x : ℝ × ℝ) :
    ∃ n : ℕ, m < n ∧ ∃ (a : ℕ → ℝ) (d : ℕ → Bool × Bool),
      (∀ i, 0 ≤ a i ∧ a i ≤ b i) ∧ ∑ i ∈ Finset.Ico m n, a i • axis (d i) = x := by
  obtain ⟨k,hk,p,hp,hx⟩ := leg hb hd m (abs_nonneg x.1)
  obtain ⟨n,hn,q,hq,hy⟩ := leg hb hd k (abs_nonneg x.2)
  let a := fun i => if i < k then p i else q i
  let d := fun i => if i < k then (false,decide (x.1 < 0)) else (true,decide (x.2 < 0))
  refine ⟨n,hk.trans hn,a,d,fun i => ?_,?_⟩
  · unfold a
    split
    · exact hp i
    exact hq i
  have hx' : ∑ i ∈ Finset.Ico m k, a i • axis (d i) = (x.1,0) := by
    refine (Finset.sum_congr rfl (g := fun i => p i • axis (false,decide (x.1 < 0)))
      (fun i hi => ?_)).trans ?_
    · simp [a,d,(Finset.mem_Ico.mp hi).2]
    rw [← Finset.sum_smul,hx,sign]
    rfl
  have hy' : ∑ i ∈ Finset.Ico k n, a i • axis (d i) = (0,x.2) := by
    refine (Finset.sum_congr rfl (g := fun i => q i • axis (true,decide (x.2 < 0)))
      (fun i hi => ?_)).trans ?_
    · simp [a,d,not_lt.mpr (Finset.mem_Ico.mp hi).1]
    rw [← Finset.sum_smul,hy,sign]
    rfl
  rw [← Finset.sum_Ico_consecutive _ hk.le hn.le,hx',hy']
  simp

end Walk

end Threshold

end QINilpotent.PaperI
