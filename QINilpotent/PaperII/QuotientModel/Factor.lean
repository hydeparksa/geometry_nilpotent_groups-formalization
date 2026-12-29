module

public import QINilpotent.PaperII.QuotientModel.Relations

/-! The lift to the semidirect sum is valued in the target algebra on the positive ideal. In degree one it has exactly the prescribed values. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open Serre PeriodicModel
open LieAlgebra.SemiDirectSum

variable {K ι N W : Type*} [Field K] [DecidableEq ι] {A : Datum ι} {o : ι}
    [LieRing N] [LieAlgebra K N] [LieRing W] [LieAlgebra K W]
    {C : Pair K N} {r : Chevalley K (A.base o) N} {z : N}
    {ψ : C.P →ₗ[K] W} {F : Node o → LieDerivation K W W}
    {h : PeriodicModel.Highest C r z} {a b : N} {U V : LieDerivation K W W}
namespace Target
variable [CharZero K] [FiniteDimensional K N] (t : Target h ψ F) (e : Layers C r z)

noncomputable def toSum := Serre.lift K (t.relations e)

theorem extra : t.toSum e (gen K A o) = inl (action K W) (ψ ⟨z,h.mem⟩) := by
  rw [toSum,lift_gen,letters,PeriodicModel.insert_self]

theorem old (i : Node o) : t.toSum e (gen K A i.val) = inr (action K W) (F i) := by
  rw [toSum,lift_gen,letters,insert_old]

theorem factors : ∃ g : upper K A o →ₗ⁅K⁆ W, ∀ x, inl (action K W) (g x) = t.toSum e x.val := by
  apply Serre.factor (inl (action K W)) ((t.toSum e).comp (upper K A o).incl) (inl_injective _)
  let f := (projr (action K W)).comp (t.toSum e)
  have zero : above K A o ≤ f.ker.toSubmodule := by
    refine above_le ?_ ?_
    · change projr (action K W) (t.toSum e (gen K A o)) = 0
      rw [t.extra,projr_inl_apply]
    intro i x m
    change f x = 0 at m
    change f ⁅gen K A i,x⁆ = 0
    rw [f.map_lie,m,lie_zero]
  intro x
  refine ⟨projl _ (t.toSum e x.val),?_⟩
  apply SemiDirectSum.ext
  · rfl
  exact (show f x.val = 0 from zero x.property).symm

theorem on_first {u : Positive K A} (m : u ∈ layer K A o 1) :
    ∃ p : C.P, e.evaluation.map u = p.val ∧ t.toSum e u = inl (action K W) (ψ p) := by
  refine layer_induction (fun n v => n = 1 →
    ∃ p : C.P, e.evaluation.map v = p.val ∧ t.toSum e v = inl (action K W) (ψ p))
      ?_ ?_ ?_ ?_ ?_ ?_ one_pos m rfl
  · exact fun _ => ⟨⟨z,h.mem⟩,e.new_generator,t.extra e⟩
  · intro _ _
    exact ⟨0,map_zero _,by rw [map_zero,map_zero,map_zero]⟩
  · intro n u v a b q
    obtain ⟨p,f,g⟩ := a q
    obtain ⟨w,j,l⟩ := b q
    exact ⟨p+w,by rw [map_add,f,j]; rfl,by rw [map_add,g,l,map_add,map_add]⟩
  · intro n r u a q
    obtain ⟨p,f,g⟩ := a q
    exact ⟨r • p,by rw [map_smul,f]; rfl,by rw [map_smul,g,map_smul,map_smul]⟩
  · intro n _ i v _ a q
    obtain ⟨p,f,g⟩ := a q
    refine ⟨⟨_,C.kp (t.lowering i).mem p.property⟩,?_,?_⟩
    · rw [e.evaluation.map.map_lie,e.old_generator,f]
    rw [LieHom.map_lie,t.old,g,right_left,(t.lowering i).on_first]
    rfl
  intro a b ha hb _ _ _ _ _ _ e
  omega

end Target

end QINilpotent.PaperII.RealLayers
