module

public import QINilpotent.PaperII.Chevalley.Extension

/-! Restriction of a system of simple generators to a stable subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable {W : Type*} [AddCommGroup W] [Module K W]
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Chevalley
variable (s : Chevalley K A L) (t : Chevalley K A (End K W)) {P : Submodule K W}

structure Stable (P : Submodule K W) : Prop where
  x : ∀ i, ∀ u ∈ P, t.X i u ∈ P
  y : ∀ i, ∀ u ∈ P, t.Y i u ∈ P

theorem Stable.h {t : Chevalley K A (End K W)} (m : t.Stable P)
    (i : ι) (u) (h : u ∈ P) : t.H i u ∈ P := by
  have e : ⁅t.X i,t.Y i⁆ = t.H i := by rw [t.xy,ite_eq_left rfl]
  rw [← e,Ring.lie_def]
  exact P.sub_mem (m.x i _ (m.y i _ h)) (m.y i _ (m.x i _ h))

def restrict (m : t.Stable P) : Chevalley K A (End K P) where
  X i := (t.X i).restrict (m.x i)
  Y i := (t.Y i).restrict (m.y i)
  H i := (t.H i).restrict (m.h i)
  hh i j := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (t.hh i j) x.val
  hx i j := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (t.hx i j) x.val
  hy i j := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (t.hy i j) x.val
  xy i j := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have e := t.xy i j
    split <;> rename_i b
    · rw [ite_eq_left b] at e
      exact DFunLike.congr_fun e x.val
    rw [ite_eq_right b] at e
    exact DFunLike.congr_fun e x.val

end Chevalley

end QINilpotent.PaperII.Serre
