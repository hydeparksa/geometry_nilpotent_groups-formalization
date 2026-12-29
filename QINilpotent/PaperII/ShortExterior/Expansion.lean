module

public import QINilpotent.PaperII.ShortExterior.Mixed

/-! Only the projected commutator survives. With the convention below the cochain differential removes the negative-root component of the mixed bracket. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}


open Function

noncomputable def transpose (b : OrthonormalBasis I ℝ U)
    (C : U →ₗ[ℝ] Module.End ℝ U) (x y : U) : U :=
  ∑ i, ⟪y,C x (b i)⟫ • b i

theorem contract_transpose (a : Compatible R C) (b : OrthonormalBasis I ℝ U)
    (X : U →ₗ[ℝ] Module.End ℝ W) (f : Alt U W k) (v : Fin k → U) (j : Fin k) (x : U) :
    ∑ i, X (b i) (f (update v j (C (b i) x))) =
      - ∑ i, X (transpose b C x (b i)) (f (update v j (b i))) := by
  calc
    _ = - ∑ i, ∑ l, ⟪b l,C x (b i)⟫ • X (b i) (f (update v j (b l))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [← map_smul]
      rw [← map_sum,contract,a.skew,f.map_update_neg,map_neg]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [transpose,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]

noncomputable def block (b : OrthonormalBasis I ℝ U)
    (C : U →ₗ[ℝ] Module.End ℝ U) (X R : U →ₗ[ℝ] Module.End ℝ W) (x y : U) (z : W) :=
  R x (X y z) - X y (R x z) - X (transpose b C x y) z

theorem alt_sum (P : I → Alt U W k) (v : Fin k → U) :
    (∑ i, P i) v = ∑ i, P i v := map_sum (value v) P Finset.univ

theorem expand (a : Compatible R C) (b : OrthonormalBasis I ℝ U)
    (X : U →ₗ[ℝ] Module.End ℝ W) (f : Alt U W (k+1)) (v : Fin (k+1) → U) :
    down b X (k+1) (d R C (k+1) f) v + d R C k (down b X k f) v =
    positive b X R (f v) + ∑ j, ∑ i,
      block b C X R (v j) (b i) (f (update v j (b i))) := by
  have t : down b X k f = ∑ i, act (X (b i)) (insert (b i) f) := rfl
  rw [t,map_sum,alt_sum,down_apply,← Finset.sum_add_distrib]
  simp_rw [← insert_apply,slot_sum a]
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := (Finset.univ : Finset I)) (t := Finset.univ)]
  simp only [positive,block,Finset.sum_add_distrib,contract_transpose a,sub_eq_add_neg,
    Finset.sum_neg_distrib]

end QINilpotent.PaperII.Short.Exterior
