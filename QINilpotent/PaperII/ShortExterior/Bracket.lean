module

public import QINilpotent.PaperII.ShortExterior.Action

/-! The contragredient representation on cochains. Insertion gives a short proof of its commutator identity. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}


noncomputable def motion (R : U →ₗ[ℝ] Module.End ℝ W) (C : U →ₗ[ℝ] Module.End ℝ U) :
    U →ₗ[ℝ] Module.End ℝ (Alt U W k) := (symbol R C 1).flip

theorem motion_apply (x : U) (f : Alt U W k) (v : Fin k → U) :
    motion R C x f v = R x (f v) + ∑ j, f (Function.update v j (C x (v j))) := by
  rw [← one_smul ℝ (∑ j, f (Function.update v j (C x (v j))))]
  exact symbol_apply _ _ _ _

theorem insert_motion (x y : U) (f : Alt U W (k+1)) :
    insert x (motion R C y f) = motion R C y (insert x f) + insert (C y x) f := by
  exact (insert_symbol 1 x y f).trans (by rw [one_smul]; rfl)

theorem insert_sub (x y : U) (f : Alt U W (k+1)) :
    insert (x-y) f = insert x f - insert y f := map_sub f.curryLeft x y

theorem motion_br (a : Compatible R C) (x y : U) (f : Alt U W k) :
    motion R C x (motion R C y f) - motion R C y (motion R C x f) =
      - motion R C (C x y) f := by
  induction k with
  | zero =>
    ext v
    simpa only [sub_apply,neg_apply,motion_apply,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      using a.reverse x y (f v)
  | succ k ih =>
    apply by_insertion
    intro z
    have e := insert_sub (C x (C y z)) (C y (C x z)) f
    rw [a.jacobi] at e
    simp only [map_sub,map_neg,insert_motion,map_add,e]
    rw [neg_add,← ih]
    abel

end QINilpotent.PaperII.Short.Exterior
