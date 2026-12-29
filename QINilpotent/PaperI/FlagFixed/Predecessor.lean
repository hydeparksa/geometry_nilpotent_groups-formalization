module

public import QINilpotent.PaperI.FlagFixed.Jump

/-! The cut at a vector and the value immediately below it. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
namespace Height
variable (b : Height V) (S : Submodule ℝ V)
open scoped Classical

def cut (x : V) := b.level (b.val x) (b.top x)

theorem mem_cut {x y : V} : y ∈ b.cut x ↔ b.val x ≤ b.val y := Iff.rfl

theorem inner_cut (x : V) : b.inner (b.cut x) = b.val x := by
  obtain ⟨y,h,e⟩ := b.inner_eq (b.cut x)
  exact le_antisymm (b.inner_le _ (b.mem_cut.mpr le_rfl)) (e ▸ b.mem_cut.mp h)

theorem outer_cut {x : V} (h : 0 < b.val x) : b.outer (b.cut x) < b.val x := by
  rcases b.outer_eq (b.cut x) with t | ⟨z,k,e⟩
  · exact t.trans_lt h
  · rw [← e]
    exact lt_of_not_ge (mt (b.mem_cut.mpr) k)

theorem jump_cut {x : V} (h : 0 < b.val x) :
    b.jump (b.cut x) = b.val x - b.outer (b.cut x) := by
  rw [jump,b.inner_cut,max_eq_right (sub_nonneg.mpr (b.outer_cut h).le)]

theorem crosses {x : V} (u : S ≠ b.cut x) (p : 0 < b.jump S) (hx : x ∈ S) :
    b.inner S ≤ b.outer (b.cut x) := by
  by_contra! h
  apply u
  apply le_antisymm
  · intro y hy
    by_contra n
    exact h.not_ge ((b.inner_le S hy).trans (b.le_outer _ n))
  · exact fun _ hy => b.up S p hx hy

noncomputable def piece (x : V) : ℝ := if x ∈ S then b.jump S else 0

theorem piece_nonneg (x : V) : 0 ≤ b.piece S x := by
  unfold piece
  split
  · exact (b.jump_mem S).1
  · exact le_rfl

theorem piece_mono {x y : V} (h : b.val x ≤ b.val y) : b.piece S x ≤ b.piece S y := by
  by_cases p : 0 < b.jump S
  · by_cases hx : x ∈ S
    · simp [piece,hx,b.up S p hx h]
    · simpa only [piece,ite_eq_right hx] using b.piece_nonneg S y
  · simp [piece,le_antisymm (le_of_not_gt p) (b.jump_mem S).1]

theorem piece_zero {x : V} (h : b.val x ≤ 0) : b.piece S x = 0 := by
  by_cases m : x ∈ S
  · have u := (b.inner_le _ m).trans (h.trans (b.outer_nonneg S))
    simp [piece,jump,max_eq_left (sub_nonpos.mpr u)]
  · exact ite_eq_right m

end Height

end QINilpotent.PaperI.Flag
