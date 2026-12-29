module

public import QINilpotent.PaperI.ChoiceBands.Summable

/-! Any choice of one subprojection in each of finitely many consecutive bands gives a single cut. -/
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
variable {f : Space S → ℝ}
variable (hf : f ∈ observations e S) {n k : ℕ} {K : ℝ}

def After (n : ℕ) (M : Space S) : Prop :=
  M.W ≤ (A.Q n).Wᗮ ∧ ∃ k, M.W ≤ (A.Q k).W

theorem after_empty (n : ℕ) : A.After n (empty S) := ⟨bot_le,0,bot_le⟩

theorem After.mono {A : Exhaustion e S} (h : A.After n M) (le : k ≤ n) : A.After k M :=
  ⟨h.1.trans (Submodule.orthogonal_le (A.mono le)),h.2⟩

include hf
theorem block (T : ℕ → Space S) (sub : ∀ i, (T i).W ≤ (A.band i).W) (n k : ℕ) :
    ∃ M : Space S, M.W ≤ (A.Q n).Wᗮ ∧ M.W ≤ (A.Q (n+k)).W ∧
      f M = ∑ i ∈ Finset.range k, f (T (i+n)) := by
  induction k with
  | zero => exact ⟨empty S,bot_le,bot_le,by rw [observation_zero hf,Finset.range_zero,Finset.sum_empty]⟩
  | succ k ih =>
    obtain ⟨M,lo,hi,eq⟩ := ih
    have hu := (sub (k+n)).trans (A.above _)
    have hv := (sub (k+n)).trans (A.below _)
    rw [add_comm k n] at hu hv
    have orth := hi.trans (flip hu)
    have h₁ := hi.trans (A.mono (Nat.le_succ (n+k)))
    have h₂ := hu.trans (Submodule.orthogonal_le (A.mono (Nat.le_add_right n k)))
    rw [Finset.sum_range_succ,← eq,add_comm k n]
    exact ⟨_,plus_le (R := (A.Q n).perp) orth lo h₂,plus_le orth h₁ hv,
      observation_add hf (A.common.cut _) h₁ hv orth⟩

theorem block_bound (bound : ∀ M, A.After n M → |f M| ≤ K)
    (T : ℕ → Space S) (sub : ∀ i, (T i).W ≤ (A.band i).W) (k : ℕ) :
    |∑ i ∈ Finset.range k, f (T (i+n))| ≤ K := by
  obtain ⟨M,lo,hi,eq⟩ := A.block hf T sub n k
  rw [← eq]
  exact bound M ⟨lo,_,hi⟩

end Exhaustion

end QINilpotent.PaperI.Choices
