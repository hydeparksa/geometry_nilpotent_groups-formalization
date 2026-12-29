module

public import QINilpotent.PaperII.PeriodicModel.Dual
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! The simple odd part controls both kinds of pairing. A non-zero equivariant map from it is injective. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {x y z a b : L} {n m : ℤ}
namespace Pair
variable (D : Pair K L) {Q : Submodule K L} {C : LinearMap.BilinForm K L}
variable {F : End K L}

def Commutes (F : End K L) := ∀ ⦃a x⦄, a ∈ D.k → x ∈ D.P → F ⁅a,x⁆ = ⁅a,F x⁆

theorem scalar_of_eigen (t : D.Commutes F) (h : x ∈ D.P) (n : x ≠ 0)
    {c : K} (e : F x = c • x) : ∀ y ∈ D.P, F y = c • y := by
  let S := D.P ⊓ F.eigenspace c
  have b : S ≠ ⊥ := (Submodule.ne_bot_iff S).mpr ⟨x,⟨h,End.mem_eigenspace_iff.mpr e⟩,n⟩
  have g : D.P ≤ S := by
    refine D.simple S inf_le_left ?_ b
    intro a ha y hy
    refine ⟨D.kp ha hy.1,End.mem_eigenspace_iff.mpr ?_⟩
    rw [t ha hy.1,End.mem_eigenspace_iff.mp hy.2,lie_smul]
  exact fun _ m => End.mem_eigenspace_iff.mp (g m).2

def Scalar : Prop := ∀ F : End K L, D.Commutes F → (∀ x ∈ D.P, F x ∈ D.P) →
  ∃ c : K, ∀ x ∈ D.P, F x = c • x

theorem scalar [IsAlgClosed K] [FiniteDimensional K L] : D.Scalar := by
  intro F t m
  by_cases b : D.P = ⊥
  · exact ⟨0,fun x h => by rw [b,Submodule.mem_bot] at h; simp [h]⟩
  have := Submodule.nontrivial_iff_ne_bot.mpr b
  obtain ⟨c,k⟩ := End.exists_eigenvalue (F.restrict m)
  obtain ⟨v,e⟩ := k.exists_hasEigenvector
  have ne : v.val ≠ 0 := fun g => e.2 (Subtype.ext g)
  exact ⟨c,D.scalar_of_eigen t v.property ne
    (congrArg (fun w : D.P => w.val) e.apply_eq_smul)⟩

theorem commute_pair (t : D.Commutes F) (m : ∀ x ∈ D.P, F x ∈ D.k)
    (h : x ∈ D.P) (k : y ∈ D.P) : ⁅F x,y⁆ = ⁅x,F y⁆ := by
  have a : ⁅F x,y⁆ - ⁅x,F y⁆ ∈ D.P := D.P.sub_mem (D.kp (m x h) k) (D.pk h (m y k))
  have b : F (⁅F x,y⁆ - ⁅x,F y⁆) = 0 := by
    rw [map_sub,t (m x h) k,← lie_skew x (F y),map_neg,t (m y k) h,lie_skew,sub_self]
  by_contra e
  have z := D.scalar_of_eigen t a (sub_ne_zero.mpr e) (b.trans (zero_smul K _).symm)
  exact e (by rw [z x h,z y k,zero_smul,zero_smul,zero_lie,lie_zero])

end Pair

end QINilpotent.PaperII.PeriodicModel
