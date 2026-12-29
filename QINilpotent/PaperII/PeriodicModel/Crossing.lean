module

public import QINilpotent.PaperII.PeriodicModel.Simple

/-! An invariant pairing between opposite parts extends symmetrically. This includes the three-dimensional vector model. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {x y z a b : L} {n m : ℤ}
namespace Pair
variable (D : Pair K L) {Q : Submodule K L} {C : LinearMap.BilinForm K L}
variable {F : End K L}

structure Crossing (F : End K L) : Prop where
  commute : D.Commutes F
  into : ∀ x ∈ D.P, F x ∈ D.k
  zero : ∀ x ∈ D.k, F x = 0

def mixed (F : End K L) : LinearMap.BilinForm K L :=
  D.T.comp F LinearMap.id + D.T.comp LinearMap.id F

theorem mixed_apply (F : End K L) (x y : L) : D.mixed F x y = D.T (F x) y + D.T x (F y) := rfl

theorem mixed_symm (F : End K L) (x y : L) : D.mixed F x y = D.mixed F y x := by
  rw [mixed_apply,mixed_apply,D.symm (F x),D.symm x,add_comm]

variable {D} (t : D.Crossing F)
include t

theorem Crossing.reverse (h : x ∈ D.P) (k : a ∈ D.k) : F ⁅x,a⁆ = ⁅F x,a⁆ := by
  rw [← lie_skew x a,map_neg,t.commute k h,lie_skew]

theorem Crossing.pk (_h : x ∈ D.P) (k : a ∈ D.k) : D.mixed F x a = D.T (F x) a := by
  rw [mixed_apply,t.zero _ k,map_zero,add_zero]

theorem Crossing.kp (k : a ∈ D.k) (h : x ∈ D.P) : D.mixed F a x = D.T a (F x) := by
  rw [mixed_symm,t.pk h k,D.symm]

theorem Crossing.kk (k : a ∈ D.k) (m : b ∈ D.k) : D.mixed F a b = 0 := by
  rw [mixed_apply,t.zero _ k,t.zero _ m,map_zero,map_zero,LinearMap.zero_apply,add_zero]

theorem Crossing.pp (h : x ∈ D.P) (m : y ∈ D.P) : D.mixed F x y = 0 := by
  rw [mixed_apply,D.orthogonal (t.into x h) m,D.symm x,D.orthogonal (t.into y m) h,add_zero]

theorem Crossing.inv (h : x ∈ D.k ∨ x ∈ D.P) (g : y ∈ D.k ∨ y ∈ D.P)
    (m : z ∈ D.k ∨ z ∈ D.P) : D.mixed F ⁅x,y⁆ z = D.mixed F x ⁅y,z⁆ := by
  rcases h with h|h <;> rcases g with g|g <;> rcases m with m|m
  · rw [t.kk (D.kk h g) m,t.kk h (D.kk g m)]
  · rw [t.kp (D.kk h g) m,t.kp h (D.kp g m),t.commute g m,D.inv]
  · rw [t.pk (D.kp h g) m,t.kp h (D.pk g m),t.commute h g,t.reverse g m,D.inv]
  · rw [t.pp (D.kp h g) m,t.kk h (D.pp g m)]
  · rw [t.pk (D.pk h g) m,t.pk h (D.kk g m),t.reverse h g,D.inv]
  · rw [t.pp (D.pk h g) m,t.pp h (D.kp g m)]
  · rw [t.kk (D.pp h g) m,t.pp h (D.pk g m)]
  · rw [t.kp (D.pp h g) m,t.pk h (D.pp g m),D.inv,
      ← D.commute_pair t.commute t.into g m,← D.inv,← D.commute_pair t.commute t.into h g,D.inv]

end Pair

end QINilpotent.PaperII.PeriodicModel
