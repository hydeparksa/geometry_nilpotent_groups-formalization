module

public import QINilpotent.PaperII.AuditOrthogonal.Frame

/-! Section 13, split:layers. All the matrix and root data are constructed
from the index set alone. The same choice works for the two attachments. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Orthogonal
open Module Matrix Set LieAlgebra
open Serre OrthogonalModel Witt PeriodicModel
open scoped RealInnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {t i : I}


theorem both (d : 3 ≤ Fintype.card I) :
    ∃ (t i : I), i ≠ t ∧
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (p : Pattern J)
      (f : System p (standard I) (plus t i Complex.I) (minus (standard I) t i Complex.I) ⊤)
      (w : Roots p (weightAx t)),
      (∀ q m : ℕ, ∀ h : q*m = 2, ∀ j : Node (none : Option J),
        (p.finalMatrix q m h).bond j.val none ≠ 0 →
          2 * ⟪(q:ℝ) • weightAx t,(w.α ∘ index J) j⟫ / (m:ℝ) =
            ‖(q:ℝ) • weightAx t‖^2) ∧
      Nonempty (Layers ((standard I).vector d)
        ((f.indexed (q := 1) (m := 2) rfl).map embed) ((standard I).block (plus t i Complex.I))) ∧
      Nonempty (Layers ((standard I).symmetric d) (f.indexed (q := 2) (m := 1) rfl)
        ((standard I).tensor (plus t i Complex.I) (plus t i Complex.I))) := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,t,n⟩ := exists_pair_ne I
  obtain ⟨J,u,v,p,⟨f⟩,⟨w⟩⟩ := operators n d
  refine ⟨t,i,n,J,u,v,p,f,w,fun _ _ h _ z => (w.coordinates h).length h (p.final_row h) z,?_,?_⟩
  · have b := f.line (q := 1) (m := 2) rfl
    rw [Nat.cast_one] at b
    have r := p.final_row (q := 1) (m := 2) rfl
    exact vector_layers d _ ((w.coordinates rfl).model_independent rfl r) b r
  have b := f.line (q := 2) (m := 1) rfl
  rw [Nat.cast_ofNat] at b
  have r := p.final_row (q := 2) (m := 1) rfl
  exact symmetric_layers d _ ((w.coordinates rfl).model_independent rfl r) b r

end QINilpotent.PaperII.Audit.Orthogonal
