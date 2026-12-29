module

public import QINilpotent.PaperII.WittPlane.Space

/-! Testing generation on an enlarged orthogonal space. All elementary exterior products lie in the algebra once this holds for the old and mixed products. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}

def Full (s : Signs ℂ I) (B : LieSubalgebra ℂ (Matrix I I ℂ)) (P : Submodule ℂ (I → ℂ)) :=
  ∀ x ∈ P, ∀ y ∈ P, s.wedge x y ∈ B

theorem swap_mem (h : s.wedge a b ∈ B) : s.wedge b a ∈ B := by
  rw [s.wedge_swap]
  exact B.neg_mem h

theorem mixed (h : s.wedge u a ∈ B) (k : s.wedge u b ∈ B)
    (t : ∀ y ∈ P, s.wedge u y ∈ B) (m : x ∈ enlarge a b P) : s.wedge u x ∈ B := by
  obtain ⟨c,d,y,f,rfl⟩ := decompose m
  rw [s.wedge_add,s.wedge_add,s.wedge_smul,s.wedge_smul]
  exact B.add_mem (B.add_mem (B.smul_mem c h) (B.smul_mem d k)) (t _ f)

theorem enlarge_full (h : Full s B P) (k : s.wedge b a ∈ B)
    (l : ∀ y ∈ P, s.wedge a y ∈ B) (r : ∀ y ∈ P, s.wedge b y ∈ B) :
    Full s B (enlarge a b P) := by
  intro u m v n
  apply mixed _ _ _ n
  · exact swap_mem (mixed (by rw [s.wedge_self]; exact B.zero_mem) (swap_mem k) l m)
  · exact swap_mem (mixed k (by rw [s.wedge_self]; exact B.zero_mem) r m)
  intro x g
  exact swap_mem (mixed (swap_mem (l _ g)) (swap_mem (r _ g)) (h _ g) m)

theorem single_full (s : Signs ℂ I) (B : LieSubalgebra ℂ (Matrix I I ℂ)) (w : I → ℂ) :
    Full s B (Submodule.span ℂ {w}) := by
  intro u h v k
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp k
  rw [s.smul_wedge,s.wedge_smul,s.wedge_self,smul_zero,smul_zero]
  exact B.zero_mem

theorem full_top (h : Full s B ⊤) : s.skews ≤ B.toSubmodule := by
  apply s.rot_span
  intro i j
  have t := h (Pi.single j 1) trivial (Pi.single i 1) trivial
  rw [s.wedge_unit] at t
  exact (B.toSubmodule.smul_mem_iff (left_ne_zero_of_mul_eq_one (s.sq j))).mp t

end QINilpotent.PaperII.Witt
