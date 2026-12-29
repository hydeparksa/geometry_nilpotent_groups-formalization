module

public import QINilpotent.PaperI.ChoiceBands.Tail

/-! Bounded readings on a tail force summable variation by retaining the two signs separately. -/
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

include hf

theorem finite_of_bounded (bound : ∀ M, A.After n M → |f M| ≤ K) : f ∈ A.finite := by
  choose T sub close using A.half f
  let U (i : ℕ) := if 0 ≤ f (T i) then T i else empty S
  let V (i : ℕ) := if 0 ≤ f (T i) then empty S else T i
  have lu (i : ℕ) : (U i).W ≤ (A.band i).W := by
    unfold U; split
    · exact sub i
    exact bot_le
  have lv (i : ℕ) : (V i).W ≤ (A.band i).W := by
    unfold V; split
    · exact bot_le
    exact sub i
  have eq (i : ℕ) : |f (T i)| = f (U i) - f (V i) := by
    unfold U V
    split
    · next h => rw [observation_zero hf,sub_zero,abs_of_nonneg h]
    · next h => rw [observation_zero hf,zero_sub,abs_of_neg (not_le.mp h)]
  refine ⟨hf,(summable_nat_add_iff n).mp ?_⟩
  apply summable_of_sum_range_le (c := 2 * (K + K)) (fun i => A.nonneg hf _)
  intro k
  refine (Finset.sum_le_sum (s := Finset.range k) (fun i _ => close (i+n))).trans ?_
  simp_rw [eq,← Finset.mul_sum,Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (by
    linarith [(le_abs_self _).trans (A.block_bound hf bound U lu k),
      (neg_le_abs _).trans (A.block_bound hf bound V lv k)])) (by norm_num)

theorem unbounded (bad : f ∉ A.finite) (n : ℕ) (K : ℝ) :
    ∃ M, A.After n M ∧ K < |f M| := by
  by_contra! h
  exact bad (A.finite_of_bounded hf h)

end Exhaustion

end QINilpotent.PaperI.Choices
