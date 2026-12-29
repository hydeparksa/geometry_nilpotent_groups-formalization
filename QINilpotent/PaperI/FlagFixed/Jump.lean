module

public import QINilpotent.PaperI.FlagFixed.Brouwer

/-! At a subspace, subtract the highest outside value from the lowest inside value. Only actual levels can have positive jump. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
namespace Height
variable (b : Height V) (S : Submodule ℝ V)

noncomputable def inner : ℝ := sInf (b.val '' (S : Set V))

noncomputable def outer : ℝ := sSup (insert 0 (b.val '' (S : Set V)ᶜ))

noncomputable def jump : ℝ := max 0 (b.inner S - b.outer S)

theorem inner_eq : ∃ x ∈ S, b.val x = b.inner S :=
  (b.finite.subset (image_subset_range _ _)).isCompact.sInf_mem
    ⟨_,mem_image_of_mem _ (S.zero_mem)⟩

theorem outer_eq : b.outer S = 0 ∨ ∃ x ∉ S, b.val x = b.outer S :=
  ((b.finite.subset (image_subset_range b.val (S : Set V)ᶜ)).insert 0).isCompact.sSup_mem
    ⟨0,mem_insert _ _⟩

theorem inner_le {x : V} (hx : x ∈ S) : b.inner S ≤ b.val x :=
  csInf_le (b.finite.subset (image_subset_range _ _)).bddBelow
    (mem_image_of_mem _ hx)

theorem outer_bound {r : ℝ} (h : r = 0 ∨ ∃ x ∉ S, b.val x = r) : r ≤ b.outer S :=
  le_csSup ((b.finite.subset (image_subset_range b.val (S : Set V)ᶜ)).insert 0).bddAbove h

theorem le_outer {x : V} (hx : x ∉ S) : b.val x ≤ b.outer S :=
  b.outer_bound S (.inr ⟨x,hx,rfl⟩)

theorem outer_nonneg : 0 ≤ b.outer S := b.outer_bound S (.inl rfl)

theorem inner_top : b.inner S ≤ 1 := (b.inner_le S S.zero_mem).trans (b.top _)

theorem jump_mem : b.jump S ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one ((sub_le_self _ (b.outer_nonneg S)).trans (b.inner_top S))⟩

theorem jump_pos : 0 < b.jump S ↔ b.outer S < b.inner S := by
  simp [jump]

theorem jump_level (p : 0 < b.jump S) :
    b.level (b.inner S) (b.inner_top S) = S := by
  ext x
  exact ⟨fun h => by
    by_contra v
    exact (b.jump_pos S |>.mp p).not_ge (le_trans h (b.le_outer S v)),b.inner_le S⟩

theorem up {x y : V} (p : 0 < b.jump S) (hx : x ∈ S) (h : b.val x ≤ b.val y) : y ∈ S := by
  rw [← b.jump_level S p]
  exact (b.inner_le S hx).trans h

end Height

end QINilpotent.PaperI.Flag
