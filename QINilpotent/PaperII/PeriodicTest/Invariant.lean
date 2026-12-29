module

public import QINilpotent.PaperII.PeriodicTest.Skew

/-! Invariance extends from the simple matrices to their generated algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
variable [Fintype ι] {φ : Positive K A →ₗ[K] K}
variable [CharZero K] {f : Evaluation s} {C : LinearMap.BilinForm K L}

theorem Represents.invariant (g : Represents f o n φ C) (k : Fixed o n φ)
    (h : Model D s o) (p : 1 < n) : D.Invariant (D.part (n-1)) C := by
  refine ⟨fun ha hy => D.k_part ha hy,?_,?_⟩
  · unfold Pair.part
    by_cases t : Even (n-1)
    · rw [ite_eq_left t]; exact D.regularK
    rw [ite_eq_right t]; exact D.regularP
  intro a x y ha hx hy
  let S := D.part (n-1)
  suffices ∀ x ∈ D.P, ∀ y ∈ S, C ⁅a,x⁆ y = -C x ⁅a,y⁆ from this _ hx _ hy
  have b : ∀ x ∈ D.P, ∃ u ∈ layer K A o 1, f.map u = x := fun _ m => h.first_onto f m
  have d : ∀ y ∈ S, ∃ v ∈ layer K A o (n-1), f.map v = y :=
    fun _ m => h.lift_part f (by omega) m
  refine h.induction (fun z => ∀ x ∈ D.P, ∀ y ∈ S, C ⁅z,x⁆ y = -C x ⁅z,y⁆)
    ?_ ?_ ?_ ?_ ?_ ?_ ha
  · intro i x u y v
    obtain ⟨_,uu,rfl⟩ := b x u
    obtain ⟨_,vv,rfl⟩ := d y v
    exact g.old_skew k i uu vv
  · intro i x u y v
    obtain ⟨_,uu,rfl⟩ := b x u
    obtain ⟨_,vv,rfl⟩ := d y v
    exact g.opposite_skew k p i uu vv
  · intro x _ y _
    simp
  · intro a b f g x u y v
    rw [add_lie,add_lie,map_add,LinearMap.add_apply,map_add,f _ u _ v,g _ u _ v,neg_add]
  · intro c a f x u y v
    rw [smul_lie,smul_lie,map_smul,LinearMap.smul_apply,map_smul,f _ u _ v,smul_neg]
  · intro a b e r f g x u y v
    rw [lie_lie,lie_lie,map_sub,LinearMap.sub_apply,map_sub,f _ (D.kp r u) _ v,
      g _ (D.kp e u) _ v,g _ u _ (D.k_part e v),f _ u _ (D.k_part r v)]
    abel

end QINilpotent.PaperII.PeriodicModel
