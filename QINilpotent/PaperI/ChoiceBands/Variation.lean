module

public import QINilpotent.PaperI.ChoiceBands.Series

/-! The band variation is the supremum of the absolute scalar reading on its invariant subspaces. -/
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

def readings (f : Space S → ℝ) (i : ℕ) :=
  {a : ℝ | ∃ T : Space S, T.W ≤ (A.band i).W ∧ a = |f T|}

noncomputable def variation (f : Space S → ℝ) (i : ℕ) := sSup (A.readings f i)

theorem inhabited (f : Space S → ℝ) (i : ℕ) : (A.readings f i).Nonempty :=
  ⟨_,A.band i,le_rfl,rfl⟩

theorem upper (i : ℕ) {b : ℝ} (h : ∀ T : Space S, T.W ≤ (A.band i).W → |f T| ≤ b) :
    A.variation f i ≤ b := by
  apply csSup_le (A.inhabited f i)
  rintro _ ⟨T,ht,rfl⟩
  exact h T ht

variable (hf : f ∈ observations e S)
include hf

theorem bounded (i : ℕ) : BddAbove (A.readings f i) := by
  obtain ⟨g,hg,he⟩ := local_form hf (A.admissible i)
  obtain ⟨K,hK⟩ := form_bound hg
  refine ⟨K,?_⟩
  rintro _ ⟨T,ht,rfl⟩
  rw [he T ht]
  exact hK T

theorem lower (h : M.W ≤ (A.band i).W) : |f M| ≤ A.variation f i :=
  le_csSup (A.bounded hf i) ⟨M,h,rfl⟩

theorem nonneg (i : ℕ) : 0 ≤ A.variation f i :=
  (abs_nonneg _).trans (A.lower hf (M := A.band i) le_rfl)

omit hf in
theorem half (f : Space S → ℝ) (i : ℕ) :
    ∃ T : Space S, T.W ≤ (A.band i).W ∧ A.variation f i ≤ 2 * |f T| := by
  by_cases h : 0 < A.variation f i
  · obtain ⟨_,⟨T,ht,rfl⟩,le⟩ :=
      exists_lt_of_lt_csSup (A.inhabited f i) (half_lt_self h)
    exact ⟨T,ht,by unfold variation; linarith⟩
  exact ⟨A.band i,le_rfl,(le_of_not_gt h).trans (by positivity)⟩

end Exhaustion

end QINilpotent.PaperI.Choices
