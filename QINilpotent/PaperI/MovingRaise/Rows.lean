module

public import QINilpotent.PaperI.MovingOrdered.Definition

/-! The rows modulo the common kernel are redundant. They nevertheless give an exact expansion for any reading that kills the kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)

theorem row_off {i j : ι} (h : f.w i ≠ f.w j) : row f i (f.e j) = 0 := by
  apply by_contradiction
  intro hn
  exact h ((f.layer_mem.mp (clean_block f _ _ (f.in_layer (i := j) rfl))) i hn)

variable [Fintype ι]

theorem rows_expand {U : Type*} [AddCommGroup U] [Module ℝ U]
    (p : V →ₗ[ℝ] U) (kill : ∀ x ∈ τ.common, p x = 0) (x : V) :
    p x = ∑ i, row f i x • p (f.e i) := by
  have he := kill _ (clean_diff f x)
  rw [map_sub,sub_eq_zero] at he
  rw [he,← show (∑ i, row f i x • f.e i) = clean f x from f.e.sum_repr _]
  simp only [map_sum,map_smul]

theorem common_of_rows {x : V} (hx : ∀ i, row f i x = 0) : x ∈ τ.common := by
  have he : (∑ i, row f i x • f.e i) = clean f x := f.e.sum_repr _
  simp only [hx,zero_smul,Finset.sum_const_zero] at he
  simpa only [← he,sub_zero] using clean_diff f x

theorem lower_zero (p : Dual ℝ V) (kill : ∀ x ∈ τ.common, p x = 0)
    (i : ι) (above : ∀ j, f.w i ≤ f.w j → p (f.e j) = 0) (x : V)
    (below : ∀ j, f.w j < f.w i → row f j x = 0) : p x = 0 := by
  rw [rows_expand f p kill]
  apply Finset.sum_eq_zero
  intro j _
  rcases le_or_gt (f.w i) (f.w j) with le | lt
  · rw [above j le,smul_zero]
  · rw [below j lt,zero_smul]

noncomputable def lower (i : ι) := Finset.univ.filter fun j => f.w j < f.w i

theorem lower_lt {i j : ι} (lt : f.w j < f.w i) : (lower f j).card < (lower f i).card := by
  apply Finset.card_lt_card
  simp only [lower,Finset.ssubset_def,Finset.subset_iff,Finset.mem_filter,
    Finset.mem_univ,true_and]
  exact ⟨fun _ h => h.trans lt,fun h => lt_irrefl _ (h lt)⟩

theorem lower_card (i : ι) : (lower f i).card < Fintype.card ι := by
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  refine ⟨Finset.subset_univ _,fun h => ?_⟩
  have t := h (Finset.mem_univ i)
  simp [lower] at t

end QINilpotent.PaperI.Moving
