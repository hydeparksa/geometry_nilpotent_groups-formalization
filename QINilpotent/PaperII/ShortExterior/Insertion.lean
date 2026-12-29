module

public import QINilpotent.PaperII.ShortExterior.Slots

/-! Insertion into the first variable anticommutes with alternation, up to evaluation in the distinguished slot. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}


def insert (x : U) : Alt U W (k+1) →ₗ[ℝ] Alt U W k where
  toFun f := f.curryLeft x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem insert_apply (x : U) (f : Alt U W (k+1)) (v : Fin k → U) :
    insert x f v = f (Matrix.vecCons x v) := rfl

theorem insert_slots (A : Module.End ℝ U) (x : U) (f : Alt U W (k+1)) :
    insert x (slots A f) = insert (A x) f + slots A (insert x f) :=
  AlternatingMap.ext fun v => slots_cons A f v x

noncomputable def alt : (U →ₗ[ℝ] Alt U W k) →ₗ[ℝ] Alt U W (k+1) where
  toFun := AlternatingMap.alternatizeUncurryFin
  map_add' := AlternatingMap.alternatizeUncurryFin_add
  map_smul' := AlternatingMap.alternatizeUncurryFin_smul

theorem alt_apply (F : U →ₗ[ℝ] Alt U W k) (v : Fin (k+1) → U) :
    alt F v = ∑ j : Fin (k+1), (-1:ℤ)^j.val • F (v j) (j.removeNth v) :=
  AlternatingMap.alternatizeUncurryFin_apply F v

theorem insert_alt (F : U →ₗ[ℝ] Alt U W (k+1)) (x : U) :
    insert x (alt F) = F x - alt ((insert x).comp F) := by
  ext v
  rw [insert_apply,alt_apply,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero,Fin.removeNth_zero]
  have e : Fin.tail (Matrix.vecCons x v) = v := rfl
  rw [e,sub_apply,alt_apply,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Matrix.cons_val_succ,remove]
  rfl

theorem by_insertion {f g : Alt U W (k+1)} (h : ∀ x, insert x f = insert x g) : f = g := by
  ext v
  have t := DFunLike.congr_fun (h (v 0)) (Fin.tail v)
  have e : Matrix.vecCons (v 0) (Fin.tail v) = v := by
    funext j
    cases j using Fin.cases <;> rfl
  simpa only [insert_apply,e] using t

end QINilpotent.PaperII.Short.Exterior
