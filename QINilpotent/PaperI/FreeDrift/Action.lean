module

public import QINilpotent.PaperI.FreeDrift.Composition
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! The drift automorphism and its linear expression in exponential
coordinates. Both inverse families have the same formula. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

namespace Drift
variable {V ι T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype T] {c : ℕ} (D : Drift V ι T) (F : Model V c) (z : T → ℝ)

noncomputable def act : F.G ≃ₜ* F.G where
  toFun := D.hom F z
  invFun := D.hom F (-z)
  left_inv x := by rw [← MonoidHom.comp_apply,← D.hom_add,neg_add_cancel,D.hom_zero]; rfl
  right_inv x := by rw [← MonoidHom.comp_apply,← D.hom_add,add_neg_cancel,D.hom_zero]; rfl
  map_mul' := map_mul _
  continuous_toFun := D.cont F z
  continuous_invFun := D.cont F (-z)

noncomputable def equiv : F.L ≃L[ℝ] F.L where
  toFun := D.linear F z
  invFun := D.linear F (-z)
  left_inv x := by rw [← D.linear_add,neg_add_cancel,D.linear_zero]
  right_inv x := by rw [← D.linear_add,add_neg_cancel,D.linear_zero]
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (D.linear F z).continuous
  continuous_invFun := (D.linear F (-z)).continuous

theorem act_apply (x : F.G) : D.act F z x = D.hom F z x := rfl

theorem equiv_apply (x : F.L) : D.equiv F z x = D.linear F z x := rfl

theorem act_symm : (D.act F z).symm = D.act F (-z) := ContinuousMulEquiv.ext fun _ => rfl

theorem equiv_symm : (D.equiv F z).symm = D.equiv F (-z) :=
  ContinuousLinearEquiv.ext rfl

theorem act_exp (x : F.L) : D.act F z (F.e.exp x) = F.e.exp (D.linear F z x) :=
  (D.exp_linear F z x).symm

theorem act_lift (v : V) : D.act F z (F.H.horizontal.lift v) = F.e.exp (D.letters F z v) :=
  D.hom_lift F z v

theorem act_fixed {k : ι} (h : k ≠ D.y) :
    D.act F z (F.H.horizontal.lift (D.b k)) = F.H.horizontal.lift (D.b k) := by
  rw [D.act_lift,D.fixed F z h]
  rfl

theorem act_y : D.act F z (F.H.horizontal.lift (D.b D.y)) =
    F.e.exp (F.i (D.b D.y) + D.correction F z) := by
  rw [D.act_lift,D.distinguished]

end Drift

end QINilpotent.PaperI.Geometry.Free
