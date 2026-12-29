module

public import QINilpotent.PaperII.Koszul.Square

/-! The anticommutator reduces to the sum of the mixed commutators over all slots. -/
@[expose] public section
namespace QINilpotent.PaperII.Koszul
open Module
open scoped RealInnerProductSpace

variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] in
theorem remove (v : Fin (k+1) → U) (x : U) (j : Fin (k+1)) :
    j.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (j.removeNth v) := by
  funext i
  cases i using Fin.cases <;> simp [Fin.removeNth]

theorem replace (f : Alt U W (k+1)) (v : Fin (k+1) → U) (x : U) (j : Fin (k+1)) :
    (-1:ℤ)^j.val • f (Matrix.vecCons x (j.removeNth v)) = f (Function.update v j x) := by
  rw [← f.map_insertNth,Fin.insertNth_removeNth]

theorem up_cons (f : Alt U W k) (v : Fin k → U) (x : U) :
    up R k f (Matrix.vecCons x v) =
      R x (f v) - ∑ j, R (v j) (f (Function.update v j x)) := by
  rw [up_apply,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero,Fin.removeNth_zero]
  have e : Fin.tail (Matrix.vecCons x v) = v := rfl
  rw [e,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  cases k with
  | zero => intro j; exact Fin.elim0 j
  | succ k =>
    intro j _
    rw [Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Matrix.cons_val_succ,remove,← replace,
      map_zsmul]

noncomputable def positive (b : OrthonormalBasis I ℝ U)
    (X R : U →ₗ[ℝ] Module.End ℝ W) (w : W) := ∑ i, X (b i) (R (b i) w)

theorem bottom (f : Alt U W 0) (v : Fin 0 → U) :
    down b X 0 (up R 0 f) v = positive b X R (f v) := by
  simp [down_apply,up_cons,positive]

theorem expand (f : Alt U W (k+1)) (v : Fin (k+1) → U) :
    down b X (k+1) (up R (k+1) f) v + up R k (down b X k f) v =
    positive b X R (f v) + ∑ j, ∑ i,
      (R (v j) (X (b i) (f (Function.update v j (b i)))) -
        X (b i) (R (v j) (f (Function.update v j (b i))))) := by
  rw [down_apply,up_apply]
  simp only [up_cons,map_sub,map_sum,Finset.sum_sub_distrib,down_apply,Finset.smul_sum,
    ← map_zsmul,replace,positive]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := Finset.univ)]
  abel

end QINilpotent.PaperII.Koszul
