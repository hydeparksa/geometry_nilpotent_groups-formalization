module

public import QINilpotent.PaperII.WittPlane.Full

/-! One new mixed product suffices. Rotate the old null vector to a vector of non-zero square, from which all old vectors are accessible. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}

theorem Full.mixed_all (g : Full s B P) (p : Perp s x P) (h : Plane s u v)
    (r : v ∈ P) (m : w ∈ P) (q : s.form w w ≠ 0)
    (t : Across s u v w) (e : s.wedge x u ∈ B) :
    ∀ z ∈ P, s.wedge x z ∈ B := by
  have f : s.wedge x w ∈ B := by
    have a := B.lie_mem (g _ r _ m) e
    rwa [s.lie_wedge (s.wedge_skew _ _),perp_wedge p r m,zero_wedge,zero_add,h.down t] at a
  intro z b
  have a := B.lie_mem (g _ m _ b) f
  rw [s.lie_wedge (s.wedge_skew _ _),perp_wedge p m b,zero_wedge,zero_add,
    s.wedge_apply,s.wedge_sub,s.wedge_smul,s.wedge_smul] at a
  have b := B.add_mem a (B.smul_mem (s.form z w) f)
  rw [sub_add_cancel] at b
  exact (B.toSubmodule.smul_mem_iff q).mp b

theorem Full.step (g : Full s B P) (p : Perp s a P) (q : Perp s b P)
    (h : Plane s a b) (e : Plane s u v)
    (l : u ∈ P) (r : v ∈ P) (m : w ∈ P) (n : s.form w w ≠ 0)
    (t : Across s u v w) (x : s.wedge b u ∈ B) (y : s.wedge v a ∈ B) :
    Full s B (enlarge a b P) := by
  have k := B.lie_mem x y
  rw [h.link ⟨p _ l,q _ l⟩ ⟨p _ r,q _ r⟩ e.pair] at k
  apply enlarge_full g _ (g.mixed_all p e.flip l m n t.swap (swap_mem y))
    (g.mixed_all q e r m n t x)
  simpa only [sub_sub_cancel] using B.sub_mem (g _ r _ l) k

end QINilpotent.PaperII.Witt
