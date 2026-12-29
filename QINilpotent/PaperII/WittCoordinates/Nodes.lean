module

public import QINilpotent.PaperII.WittCoordinates.Step

/-! Relabelling the ordinary nodes after inserting the extra generator. This works for either choice of the extra row. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

variable {J V : Type*} [DecidableEq J] {d : Pattern J}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e f g : V}

def index (J : Type*) : Node (none : Option J) ≃ J where
  toFun
    | ⟨some i,_⟩ => i
    | ⟨none,h⟩ => (h rfl).elim
  invFun i := ⟨some i,by simp⟩
  left_inv := by rintro ⟨_|i,b⟩; exact (b rfl).elim; rfl
  right_inv _ := rfl

variable {q m : ℕ}

omit [DecidableEq J] in
theorem some_index (i : Node (none : Option J)) : some (index J i) = i.val := by
  rcases i with ⟨_|i,b⟩
  · exact (b rfl).elim
  rfl

theorem Pattern.base_entry (d : Pattern J) (p : q*m = 2)
    (i j : Node (none : Option J)) :
    ((d.finalMatrix q m p).base none).entry i j = d.A.entry (index J i) (index J j) := by
  rw [entry_base,← some_index i,← some_index j]
  simp [Datum.entry,finalMatrix,prepend]

omit [DecidableEq J] in
theorem Pattern.new_label (d : Pattern J) (p : q*m = 2) (i : Node (none : Option J)) :
    (d.finalMatrix q m p).bond i.val none = q * d.mark (index J i) := by
  rw [← some_index i]
  rfl

theorem Roots.coordinates (c : Roots d e) (p : q*m = 2) :
    Coordinates (d.finalMatrix q m p) none (c.α ∘ index J) e q where
  unit := c.unit
  span := by rw [(index J).surjective.range_comp]; exact c.span
  independent := c.independent.comp _ (index J).injective
  old i j := by rw [d.base_entry]; exact c.cartan _ _
  first i := by
    rw [Function.comp_apply,c.first]
    rcases d.binary (index J i) with h|h
    · exact .inr (.inl (by rw [h,Nat.cast_zero]))
    exact .inr (.inr (by rw [h,Nat.cast_one]))
  labels i := by
    rw [real_inner_smul_right,d.new_label,Nat.cast_mul,Function.comp_apply]
    linear_combination (q:ℝ) * c.label (index J i)

end QINilpotent.PaperII.Witt
