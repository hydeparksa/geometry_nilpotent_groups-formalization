module

public import QINilpotent.PaperII.ShortExterior.Square

/-! Contracting the full cochain differential against only the lowering term. No adjoint for the bracket term is needed. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}


noncomputable def act (A : Module.End ℝ W) : Module.End ℝ (Alt U W k) :=
  LinearMap.compAlternatingMapₗ ℝ A

theorem act_apply (A : Module.End ℝ W) (f : Alt U W k) (v : Fin k → U) :
    act A f v = A (f v) := rfl

theorem mixed (A : Module.End ℝ W) (f : Alt U W k) (v : Fin (k+1) → U) :
    d R C k (act A f) v - A (d R C k f v) =
      ∑ j : Fin (k+1), (-1:ℤ)^j.val •
        (R (v j) (A (f (j.removeNth v))) - A (R (v j) (f (j.removeNth v)))) := by
  simp only [d,LinearMap.comp_apply,alt_apply,symbol_apply,act_apply,map_sum,map_zsmul,
    map_add,map_smul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← smul_sub,add_sub_add_right_eq_sub]

theorem mixed_cons (A : Module.End ℝ W) (x : U) (f : Alt U W (k+1)) (v : Fin (k+1) → U) :
    d R C k (act A (insert x f)) v - A (d R C k (insert x f) v) =
      ∑ j, (R (v j) (A (f (Function.update v j x))) -
        A (R (v j) (f (Function.update v j x)))) := by
  rw [mixed]
  simp only [insert_apply,smul_sub,← map_zsmul,replace]

theorem slot_sum (a : Compatible R C) (A : Module.End ℝ W) (x : U)
    (f : Alt U W (k+1)) (v : Fin (k+1) → U) :
    A (insert x (d R C (k+1) f) v) + d R C k (act A (insert x f)) v =
      A (R x (f v)) + ∑ j, (R (v j) (A (f (Function.update v j x))) -
        A (R (v j) (f (Function.update v j x))) +
        A (f (Function.update v j (C x (v j))))) := by
  rw [insert_d a,sub_apply,motion_apply,map_sub,map_add,map_sum,Finset.sum_add_distrib,
    ← mixed_cons]
  abel

end QINilpotent.PaperII.Short.Exterior
