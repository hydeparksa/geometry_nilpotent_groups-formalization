module

public import QINilpotent.PaperI.ChoiceDetection.Cofinal

/-! Insert one extra cut between successive stages of a cofinal subsequence. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
namespace Exhaustion
variable (A : Exhaustion e S) {i j : ℕ}
variable {P : ℕ → Space S}

theorem interleave (r : ℕ → ℕ → Space S) (t : ∀ i j, A.After j (r i j)) :
    ∃ (s : ℕ → ℕ) (P : ℕ → Space S), (∀ n, n ≤ s n) ∧ Common e P ∧
      Monotone (fun j => (P j).W) ∧ ∀ f ∈ observations e S, ∀ i,
        f (r i (s i)) = f (P (2*i+1)) - f (P (2*i)) := by
  obtain ⟨s,hs,inc,sub⟩ := A.sequence r t
  let R (i : ℕ) := plus (A.Q (s i)) (r i (s i))
  let P (n : ℕ) := if n%2 = 0 then A.Q (s (n/2)) else R (n/2)
  have even (i : ℕ) : P (2*i) = A.Q (s i) := by simp [P]
  have odd (i : ℕ) : P (2*i+1) = R i := by
    unfold P
    rw [ite_eq_right (by omega),show (2*i+1)/2 = i by omega]
  have ort (i : ℕ) := flip (t i (s i)).1
  have up (i : ℕ) := A.mono (inc.monotone (Nat.le_succ i))
  have below (i : ℕ) : (R i).W ≤ (A.Q (s (i+1))).W := plus_le (ort i) (up i) (sub i)
  have mono : Monotone (fun j => (P j).W) := by
    apply monotone_nat_of_le_succ
    intro n
    obtain ⟨i,rfl|rfl⟩ := Nat.even_or_odd' n
    · rw [even,odd]
      exact left_le (ort i)
    rw [show 2*i+1+1 = 2*(i+1) by omega,even,odd]
    exact below i
  refine ⟨s,P,hs,A.cofinal ?_ mono ?_,mono,fun f hf i => ?_⟩
  · intro j
    obtain ⟨i,rfl|rfl⟩ := Nat.even_or_odd' j
    · rw [even]; exact A.common.cut _
    rw [odd]
    exact subcut (A.common.cut _) (below i)
  · intro i
    exact ⟨2*i,by rw [even]; exact A.mono (hs i)⟩
  rw [odd,even,eq_sub_iff_add_eq,add_comm]
  exact (observation_add hf (A.common.cut _) (up i) (sub i) (ort i)).symm

end Exhaustion

end QINilpotent.PaperI.Choices
