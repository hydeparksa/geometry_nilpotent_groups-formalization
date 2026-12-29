module

public import QINilpotent.PaperII.WittPlane.Link

/-! Adjoining two directions to a subspace. The tests for perpendicularity and for generation reduce to the two new vectors and the original space. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}

def enlarge (a b : I → ℂ) (P : Submodule ℂ (I → ℂ)) :=
  Submodule.span ℂ {a} ⊔ Submodule.span ℂ {b} ⊔ P

omit [DecidableEq I]
section
omit [Fintype I]

theorem old_le (a b : I → ℂ) : P ≤ enlarge a b P := le_sup_right

theorem mem_left (a b : I → ℂ) (P : Submodule ℂ (I → ℂ)) : a ∈ enlarge a b P :=
  (show Submodule.span ℂ {a} ≤ enlarge a b P from le_sup_left.trans le_sup_left)
    (Submodule.subset_span (mem_singleton _))

theorem mem_right (a b : I → ℂ) (P : Submodule ℂ (I → ℂ)) : b ∈ enlarge a b P :=
  (show Submodule.span ℂ {b} ≤ enlarge a b P from le_sup_right.trans le_sup_left)
    (Submodule.subset_span (mem_singleton _))

theorem decompose (h : x ∈ enlarge a b P) :
    ∃ c d : ℂ, ∃ y ∈ P, x = c • a + d • b + y := by
  obtain ⟨z,r,y,p,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨u,g,v,t,rfl⟩ := Submodule.mem_sup.mp r
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp g
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp t
  exact ⟨c,d,y,p,rfl⟩

theorem enlarge_le (l : a ∈ Q) (r : b ∈ Q) (g : P ≤ Q) : enlarge a b P ≤ Q :=
  sup_le (sup_le (Submodule.span_le.mpr (singleton_subset_iff.mpr l))
    (Submodule.span_le.mpr (singleton_subset_iff.mpr r))) g

end

theorem perp_enlarge (l : s.form x a = 0) (r : s.form x b = 0) (p : Perp s x P) :
    Perp s x (enlarge a b P) := by
  intro u m
  obtain ⟨c,d,y,h,rfl⟩ := decompose m
  rw [s.form_add,s.form_add,s.form_smul,s.form_smul,l,r,p _ h,mul_zero,mul_zero,add_zero,add_zero]

theorem perp_wedge (p : Perp s x P) (h : u ∈ P) (k : v ∈ P) : s.wedge u v *ᵥ x = 0 := by
  rw [s.wedge_apply,s.form_symm u x,s.form_symm v x,p _ h,p _ k,zero_smul,zero_smul,sub_zero]

end QINilpotent.PaperII.Witt
