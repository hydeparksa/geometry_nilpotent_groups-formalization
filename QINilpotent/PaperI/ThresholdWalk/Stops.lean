module

public import QINilpotent.PaperI.ThresholdWalk.Legs

/-! Successive arrivals can be concatenated with one deterministic choice of a step and direction at every index. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold

namespace Walk
variable {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (hd : ¬Summable b)

noncomputable def walk (a : ℕ → ℝ) (d : ℕ → Bool × Bool) (n : ℕ) :=
  ∑ i ∈ Finset.range n, a i • axis (d i)

theorem identify {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ B : ℕ → ℕ, ∀ n i, i ∈ Finset.Ico (k n) (k (n+1)) → B i = n := by
  have he (i : ℕ) : ∃ n, i < k (n+1) := ⟨i,lt_of_lt_of_le (Nat.lt_succ_self i) (hk.id_le _)⟩
  refine ⟨fun i => Nat.find (he i),fun n i hi => ?_⟩
  have h := Finset.mem_Ico.mp hi
  refine le_antisymm (Nat.find_min' (he i) h.2) (not_lt.mp fun lt => ?_)
  exact (not_lt.mpr ((hk.monotone (Nat.succ_le_iff.mpr lt)).trans h.1)) (Nat.find_spec (he i))

include hb hd

theorem stops (x : ℕ → ℝ × ℝ) (zero : x 0 = 0) :
    ∃ (a : ℕ → ℝ) (d : ℕ → Bool × Bool) (k : ℕ → ℕ),
      (∀ i, 0 ≤ a i ∧ a i ≤ b i) ∧ StrictMono k ∧ ∀ n, walk a d (k n) = x n := by
  choose N hN A D hA hD using fun m n => arrive hb hd m (x (n+1)-x n)
  let k : ℕ → ℕ := Nat.rec 0 (fun n t => N t n)
  have succ (n) : k (n+1) = N (k n) n := rfl
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun n => hN (k n) n
  obtain ⟨B,hB⟩ := identify hk
  let a := fun i => A (k (B i)) (B i) i
  let d := fun i => D (k (B i)) (B i) i
  refine ⟨a,d,k,fun i => hA _ _ i,hk,fun n => ?_⟩
  induction n with
  | zero => simp [walk,k,zero]
  | succ n ih =>
    have step : walk a d (k (n+1)) - walk a d (k n) = x (n+1)-x n := by
      rw [walk,walk,← Finset.sum_Ico_eq_sub _ (hk.monotone (Nat.le_succ _)),← hD (k n) n]
      refine Finset.sum_congr (congrArg (Finset.Ico (k n)) (succ n)) fun i hi => ?_
      simp only [a,d,hB _ _ hi]
    rw [ih] at step
    exact sub_left_inj.mp step

end Walk

end Threshold

end QINilpotent.PaperI
