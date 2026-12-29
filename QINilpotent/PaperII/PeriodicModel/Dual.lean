module

public import QINilpotent.PaperII.PeriodicModel.Pair

/-! Use the trace form to write a pairing with one of the two parts as a linear map into that part. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {x y z a b : L} {n m : ℤ}
namespace Pair
variable (D : Pair K L) {Q : Submodule K L} {C : LinearMap.BilinForm K L}

structure Invariant (Q : Submodule K L) (C : LinearMap.BilinForm K L) : Prop where
  stable : ∀ {a y}, a ∈ D.k → y ∈ Q → ⁅a,y⁆ ∈ Q
  regular : (D.T.restrict Q).Nondegenerate
  skew : ∀ {a x y}, a ∈ D.k → x ∈ D.P → y ∈ Q → C ⁅a,x⁆ y = -C x ⁅a,y⁆

theorem eq_of_trace (r : (D.T.restrict Q).Nondegenerate) (p : x ∈ Q) (q : y ∈ Q)
    (h : ∀ z ∈ Q, D.T x z = D.T y z) : x = y := by
  have t : (⟨x,p⟩ : Q) - ⟨y,q⟩ = 0 := by
    apply r.1
    intro z
    change D.T (x-y) z.val = 0
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    exact h _ z.property
  exact congrArg Subtype.val (sub_eq_zero.mp t)

variable [FiniteDimensional K L]

noncomputable def dual (r : (D.T.restrict Q).Nondegenerate) (C : LinearMap.BilinForm K L) :
    End K L :=
  Q.subtype.comp (((D.T.restrict Q).toDual r).symm.toLinearMap.comp (C.compl₂ Q.subtype))

theorem dual_mem (r : (D.T.restrict Q).Nondegenerate) (C : LinearMap.BilinForm K L) (x : L) :
    D.dual r C x ∈ Q := Subtype.property _

theorem dual_apply (r : (D.T.restrict Q).Nondegenerate) (C : LinearMap.BilinForm K L) (x : L)
    (h : y ∈ Q) : D.T (D.dual r C x) y = C x y :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := r) ((C.compl₂ Q.subtype) x) ⟨y,h⟩

theorem dual_eq (h : x ∈ D.P) : D.dual D.regularP D.T x = x :=
  D.eq_of_trace D.regularP (D.dual_mem _ _ _) h (fun _ m => D.dual_apply _ _ _ m)

theorem dual_zero (h : x ∈ D.k) : D.dual D.regularP D.T x = 0 := by
  refine D.eq_of_trace D.regularP (D.dual_mem _ _ _) D.P.zero_mem ?_
  intro y m
  rw [D.dual_apply _ _ _ m,D.orthogonal h m,map_zero,LinearMap.zero_apply]

theorem dual_commute (m : D.Invariant Q C) (h : a ∈ D.k) (p : x ∈ D.P) :
    D.dual m.regular C ⁅a,x⁆ = ⁅a,D.dual m.regular C x⁆ := by
  refine D.eq_of_trace m.regular (D.dual_mem _ _ _) (m.stable h (D.dual_mem _ _ _)) ?_
  intro y q
  rw [D.dual_apply _ _ _ q,m.skew h p q,← D.dual_apply m.regular C x (m.stable h q),
    D.skew,neg_neg]

end Pair

end QINilpotent.PaperII.PeriodicModel
