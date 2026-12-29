module

public import QINilpotent.PaperII.SymbolComplexVector.Maps

/-! Conjugation on complexifications. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest
open scoped TensorProduct ComplexConjugate

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]

noncomputable def bar (x : Vec E) := inc (re x) - Complex.I • inc (im x)

theorem bar_inc (x : E) : bar (inc x) = inc x := by
  rw [bar,re_inc,im_inc,map_zero,smul_zero,sub_zero]

theorem bar_add (x y : Vec E) : bar (x+y) = bar x + bar y := by
  simp only [bar,map_add,smul_add]
  abel

theorem bar_inc_smul (t : ℂ) (x : E) : bar (t • inc x) = conj t • inc x := by
  rw [bar,re_smul,im_smul,map_smul,map_smul,cast_smul,cast_smul,smul_smul,← sub_smul]
  congr 1
  apply Complex.ext <;> simp

theorem bar_smul (t : ℂ) (x : Vec E) : bar (t • x) = conj t • bar x := by
  rw [← expansion x,smul_add,bar_add,smul_smul,bar_inc_smul,bar_inc_smul,bar_add,bar_inc,
    bar_inc_smul,map_mul,smul_add,smul_smul]

theorem bar_bar (x : Vec E) : bar (bar x) = x := by
  induction x using vec_induction with
  | real v => rw [bar_inc,bar_inc]
  | add v w p q => rw [bar_add,bar_add,p,q]
  | mul r x m => rw [bar_smul,bar_smul,starRingEnd_self_apply,m]

theorem bar_base (f : E →ₗ[ℝ] F) (x : Vec E) : bar (base f x) = base f (bar x) := by
  rw [bar,re_base,im_base,bar,map_sub,map_smul,base_inc,base_inc]

end SymbolComplex

end QINilpotent.PaperII
