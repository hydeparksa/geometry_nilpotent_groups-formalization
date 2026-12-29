module

public import QINilpotent.PaperII.Koszul.Operators

/-! Commuting lowerings make the contraction a differential. -/
@[expose] public section
namespace QINilpotent.PaperII.Koszul
open Module
open scoped RealInnerProductSpace

variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}

theorem swap (f : Alt U W (k+2)) (v : Fin k → U) (x y : U) :
    f (Matrix.vecCons x (Matrix.vecCons y v)) = -f (Matrix.vecCons y (Matrix.vecCons x v)) := by
  have h := f.curryLeft_same (x+y)
  rw [map_add f.curryLeft,AlternatingMap.curryLeft_add,LinearMap.add_apply,map_add,map_add,
    f.curryLeft_same,f.curryLeft_same,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h v)

theorem square (h : ∀ u v z, X u (X v z) = X v (X u z)) (f : Alt U W (k+2)) :
    down b X k (down b X (k+1) f) = 0 := by
  apply AlternatingMap.ext
  intro v
  change _ = (0 : W)
  apply smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0)
  dsimp only
  rw [smul_zero,two_smul]
  apply eq_neg_iff_add_eq_zero.mp
  simp only [down_apply,map_sum,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [swap,map_neg,map_neg,h]

end QINilpotent.PaperII.Koszul
