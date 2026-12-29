module

public import QINilpotent.PaperII.ShortExterior.Cartan

/-! Cartan's formula proves equivariance and then the square-zero identity by induction on the exterior degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}


theorem motion_exchange (a : Compatible R C) (x y : U) (f : Alt U W k) :
    motion R C x (motion R C y f) + motion R C (C x y) f =
      motion R C y (motion R C x f) := by
  have t := motion_br a x y f
  rw [← sub_eq_zero,add_sub_right_comm,t,neg_add_cancel]

theorem motion_d (a : Compatible R C) (x : U) (f : Alt U W k) :
    motion R C x (d R C k f) = d R C k (motion R C x f) := by
  induction k with
  | zero =>
    apply by_insertion
    intro y
    simp only [insert_motion,insert_zero,motion_exchange a]
  | succ k ih =>
    apply by_insertion
    intro y
    rw [insert_motion,insert_d a,insert_d a,insert_d a,insert_motion,map_sub,map_add,ih,
      ← motion_exchange a x y f]
    abel

theorem square (a : Compatible R C) (f : Alt U W k) :
    d R C (k+1) (d R C k f) = 0 := by
  induction k with
  | zero =>
    apply by_insertion
    intro x
    rw [insert_d a,insert_zero,motion_d a,sub_self,map_zero]
  | succ k ih =>
    apply by_insertion
    intro x
    rw [insert_d a,insert_d a,motion_d a,map_sub,ih,sub_zero,sub_self,map_zero]

end QINilpotent.PaperII.Short.Exterior
