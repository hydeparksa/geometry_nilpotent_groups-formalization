module

public import QINilpotent.PaperI.FlagFixed.Reconstruct

/-! Omitting any collection of jumps decreases heights and contracts all height differences. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
namespace Height
variable (b : Height V) (s : Finset (Submodule ℝ V))
open scoped Classical

theorem enough : ∃ t : Finset (Submodule ℝ V), s ⊆ t ∧ ∀ S, 0 < b.jump S → S ∈ t := by
  let L := fun r => if h : r ≤ (1 : ℝ) then b.level r h else ⊥
  let h := b.finite.image L
  refine ⟨s ∪ h.toFinset,Finset.subset_union_left,fun S p =>
    Finset.mem_union.mpr (.inr (h.mem_toFinset.mpr ?_))⟩
  obtain ⟨x,_,e⟩ := b.inner_eq S
  refine ⟨b.inner S,⟨x,e⟩,?_⟩
  simp [L,b.inner_top S,b.jump_level S p]

theorem total_nonneg (x : V) : 0 ≤ b.total s x :=
  Finset.sum_nonneg fun S _ => b.piece_nonneg S x

theorem subtotal (n : ∀ x, 0 ≤ b.val x) (x : V) : b.total s x ≤ b.val x := by
  obtain ⟨t,h,a⟩ := b.enough s
  rw [← b.reconstruct t n a x]
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun S _ _ => b.piece_nonneg S x)

theorem contract (n : ∀ x, 0 ≤ b.val x) (x y : V) :
    b.total s x - b.total s y ≤ max 0 (b.val x - b.val y) := by
  rcases le_total (b.val x) (b.val y) with l | l
  · have u : b.total s x ≤ b.total s y := Finset.sum_le_sum fun S _ => b.piece_mono S l
    exact (sub_nonpos.mpr u).trans (le_max_left _ _)
  · obtain ⟨t,h,a⟩ := b.enough s
    apply le_trans _ (le_max_right _ _)
    rw [← b.reconstruct t n a x,← b.reconstruct t n a y]
    simp only [total,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum_of_subset_of_nonneg h
      (fun S _ _ => sub_nonneg.mpr (b.piece_mono S l))

end Height

end QINilpotent.PaperI.Flag
