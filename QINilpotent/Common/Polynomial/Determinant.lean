module

public import QINilpotent.Common.Polynomial.Regularity

/-! The determinant of a polynomial family of endomorphisms. -/
@[expose] public section
namespace QINilpotent
open Module

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]

theorem PolynomialMap.prod {ι : Type*} (s : Finset ι) {u : ι → E → ℝ}
    (m : ∀ i ∈ s, PolynomialMap (u i)) : PolynomialMap (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i s n ih =>
    simp only [Finset.prod_insert n]
    exact (m _ (Finset.mem_insert_self _ _)).smul (ih fun j a => m j (Finset.mem_insert_of_mem a))

theorem PolynomialMap.det [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {A : E → F →ₗ[ℝ] F} (h : PolynomialMap A) : PolynomialMap (fun x => (A x).det) := by
  let b := finBasis ℝ F
  simp only [← LinearMap.det_toMatrix b, Matrix.det_apply, Units.smul_def, zsmul_eq_mul,
    LinearMap.toMatrix_apply]
  refine .sum _ fun σ _ => (PolynomialMap.const _).smul (.prod _ fun j _ => ?_)
  exact h.map ((b.coord (σ j)).comp (LinearMap.applyₗ (b j)))

theorem PolynomialMap.detCLM [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E → F →L[ℝ] F} (h : PolynomialMap A) : PolynomialMap (fun x => (A x).det) :=
  (h.map (ContinuousLinearMap.coeLM ℝ)).det

end QINilpotent
