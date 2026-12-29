module

public import QINilpotent.PaperI.FlagRigidity.Separate

/-! One non-vanishing minor suffices to recognise injectivity on a neighbourhood. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup W] [Module ℝ W]

theorem injective_test {A : E → E →ₗ[ℝ] W} {x : E}
    (h : ∀ u, PolynomialMap (fun v => A v u)) (k : Function.Injective (A x)) :
    ∃ f : E → ℝ, PolynomialMap f ∧ f x ≠ 0 ∧ ∀ v, f v ≠ 0 → Function.Injective (A v) := by
  obtain ⟨r,hr⟩ := (A x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr k)
  let B := fun v => r.comp (A v)
  have p : PolynomialMap B := by
    let b := Module.finBasis ℝ E
    have q : PolynomialMap (fun v i => B v (b i)) :=
      PolynomialMap.pi fun i => (h (b i)).map r
    have e : (fun v => (b.constr ℝ) (fun i => B v (b i))) = B := by
      funext v
      exact b.ext fun i => b.constr_basis ℝ _ i
    exact e ▸ q.map (b.constr ℝ).toLinearMap
  refine ⟨_,p.det,?_,?_⟩
  · simp [B,hr]
  · intro v hv u w e
    have i := LinearMap.ker_eq_bot.mp ((B v).isUnit_iff_ker_eq_bot.mp
      ((B v).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hv)))
    exact i (congrArg r e)

end QINilpotent.PaperI.Flag
