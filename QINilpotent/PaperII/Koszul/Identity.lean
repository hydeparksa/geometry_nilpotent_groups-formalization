module

public import QINilpotent.PaperII.Koszul.Rotation

/-! The rank-one Laplacian on invariant maps, before the positivity argument. -/
@[expose] public section
namespace QINilpotent.PaperII.Koszul
open Module
open scoped RealInnerProductSpace

variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}

def Mixed (X R : U →ₗ[ℝ] Module.End ℝ W) (μ : ℝ) (f : Alt U W k) : Prop :=
  ∀ x y v, R x (X y (f v)) - X y (R x (f v)) =
    ⟪y,x⟫ • μ • f v + ∑ j, f (Function.update v j (spin x y (v j)))

theorem slot {μ : ℝ} {f : Alt U W k} (h : Mixed X R μ f) (b : OrthonormalBasis I ℝ U)
    (v : Fin k → U) (j : Fin k) :
    ∑ i, (R (v j) (X (b i) (f (Function.update v j (b i)))) -
        X (b i) (R (v j) (f (Function.update v j (b i))))) =
      (μ + 2 * ((Fintype.card I:ℝ) - k)) • f v := by
  simp_rw [h _ _ _,smul_comm _ μ]
  rw [Finset.sum_add_distrib,← Finset.smul_sum,contract,Function.update_eq_self,
    contribution,add_smul]

theorem identity {μ : ℝ} {f : Alt U W (k+1)} (h : Mixed X R μ f)
    (b : OrthonormalBasis I ℝ U) (v : Fin (k+1) → U) :
    down b X (k+1) (up R (k+1) f) v + up R k (down b X k f) v =
    positive b X R (f v) +
      (((k+1:ℕ):ℝ) * (μ + 2 * ((Fintype.card I:ℝ) - (k+1:ℕ)))) • f v := by
  rw [expand]
  simp_rw [slot h]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,mul_smul,Nat.cast_smul_eq_nsmul]

scoped instance finiteAlt [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] :
    FiniteDimensional ℝ (Alt U W k) :=
  FiniteDimensional.of_injective exteriorPower.alternatingMapLinearEquiv.toLinearMap
    exteriorPower.alternatingMapLinearEquiv.injective

theorem beyond [FiniteDimensional ℝ U] (h : finrank ℝ U < k) (f : Alt U W k) : f = 0 := by
  have : Subsingleton ↥(⋀[ℝ]^k U) := (finrank_zero_iff (R:=ℝ)).mp (by
    rw [exteriorPower.finrank_eq,Nat.choose_eq_zero_of_lt h])
  apply exteriorPower.alternatingMapLinearEquiv.injective
  rw [map_zero]
  exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero,map_zero]

end QINilpotent.PaperII.Koszul
