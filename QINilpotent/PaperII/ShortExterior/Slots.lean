module

public import QINilpotent.PaperII.Koszul.Cancellation

/-! The sum of the infinitesimal substitutions in a fixed exterior degree. The contraction identity isolates the substitution in the first position. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}


noncomputable def slots (A : Module.End ℝ U) : ∀ {k}, Alt U W k → Alt U W k
  | 0, _ => 0
  | _+1, f => AlternatingMap.alternatizeUncurryFin (f.curryLeft.comp A)

theorem slots_apply (A : Module.End ℝ U) (f : Alt U W k) (v : Fin k → U) :
    slots A f v = ∑ j, f (Function.update v j (A (v j))) := by
  cases k with
  | zero => simp [slots]
  | succ k =>
    rw [slots,AlternatingMap.alternatizeUncurryFin_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact replace _ _ _ _

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] in
theorem update_cons {U : Type*} (x y : U) (v : Fin k → U) (j : Fin k) :
    Function.update (Matrix.vecCons x v) j.succ y =
      Matrix.vecCons x (Function.update v j y) := by
  funext i
  cases i using Fin.cases <;> simp [Function.update_apply,Ne.symm (Fin.succ_ne_zero _)]

theorem slots_cons (A : Module.End ℝ U) (f : Alt U W (k+1)) (v : Fin k → U) (x : U) :
    slots A f (Matrix.vecCons x v) =
      f (Matrix.vecCons (A x) v) + slots A (f.curryLeft x) v := by
  rw [slots_apply,Fin.sum_univ_succ,slots_apply]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,update_cons]
  congr 2
  funext i
  cases i using Fin.cases <;> simp

theorem slots_add (A B : Module.End ℝ U) (f : Alt U W k) :
    slots (A+B) f = slots A f + slots B f := by
  ext v
  simp only [slots_apply,LinearMap.add_apply,AlternatingMap.map_update_add,
    add_apply,Finset.sum_add_distrib]

theorem slots_smul (t : ℝ) (A : Module.End ℝ U) (f : Alt U W k) :
    slots (t • A) f = t • slots A f := by
  ext v
  simp only [slots_apply,LinearMap.smul_apply,AlternatingMap.map_update_smul,
    smul_apply,Finset.smul_sum]

end QINilpotent.PaperII.Short.Exterior
