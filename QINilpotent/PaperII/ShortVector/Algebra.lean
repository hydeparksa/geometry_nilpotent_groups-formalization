module

public import QINilpotent.PaperII.HighestGraph.Input
public import QINilpotent.PaperII.ImageGeneration.Last

/-! Restricting to the two matrix spaces. The even part acts by inner derivations on their sum. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set RankOne OrthogonalModel PeriodicModel
open scoped RealInnerProductSpace InnerProduct

namespace PairModel
variable {W : Type*} [LieRing W] [LieAlgebra ℝ W] {P : Pair ℝ W} {a b z : W}
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {r : ℝ}

def algebra (P : Pair ℝ W) : LieSubalgebra ℝ W := by
  refine ⟨P.k ⊔ P.P, ?_⟩
  intro x y g h
  obtain ⟨a,u,b,v,rfl⟩ := Submodule.mem_sup.mp g
  obtain ⟨c,m,d,n,rfl⟩ := Submodule.mem_sup.mp h
  rw [add_lie,lie_add,lie_add]
  exact (P.k ⊔ P.P).add_mem
    ((P.k ⊔ P.P).add_mem (Submodule.mem_sup_left (P.kk u m)) (Submodule.mem_sup_right (P.kp u n)))
    ((P.k ⊔ P.P).add_mem (Submodule.mem_sup_right (P.pk v m)) (Submodule.mem_sup_left (P.pp v n)))

noncomputable def act (m : a ∈ P.k) : End ℝ (algebra P) :=
  LieAlgebra.ad ℝ (algebra P) ⟨a,Submodule.mem_sup_left m⟩

noncomputable def includeOdd (P : Pair ℝ W) : P.P →ₗ[ℝ] algebra P :=
  Submodule.inclusion (show P.P ≤ (algebra P).toSubmodule from le_sup_right)

theorem act_apply (m : a ∈ P.k) (x : algebra P) : (act m x).val = ⁅a,x.val⁆ := rfl

theorem separate (m : a ∈ P.k) (n : b ∈ P.P) (e : a + b = 0) : a = 0 ∧ b = 0 := by
  have t := Submodule.disjoint_def.mp P.disjoint a m
    (by rw [eq_neg_of_add_eq_zero_left e]; exact P.P.neg_mem n)
  exact ⟨t,by rwa [t,zero_add] at e⟩

def commutant (Z : Submodule ℝ W) : Submodule ℝ W where
  carrier := {z | ∀ x ∈ Z, ⁅x,z⁆ = 0}
  zero_mem' := fun x _ => lie_zero x
  add_mem' := fun g h x m => by rw [lie_add,g x m,h x m,zero_add]
  smul_mem' := fun c _ g x m => by rw [lie_smul,g x m,smul_zero]

end PairModel

end QINilpotent.PaperII.Short
