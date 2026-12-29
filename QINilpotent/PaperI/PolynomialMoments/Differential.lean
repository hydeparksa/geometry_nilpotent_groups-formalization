module

public import QINilpotent.PaperI.PolynomialMoments.Coordinates

/-! The directional derivative depends polynomially on point and direction. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : E → F} {x v : W → E}

theorem poly_differential (p : PolynomialMap A) (hx : PolynomialMap x) (hv : PolynomialMap v) :
    PolynomialMap (fun w => fderiv ℝ A (x w) (v w)) := by
  obtain ⟨B,hB,eB⟩ := poly_slope p
  simp_rw [← poly_slope_deriv p hB eB]
  exact hB.comp ((PolynomialMap.const _).pair (hx.pair hv))

theorem poly_directions (p : PolynomialMap A) (hx : PolynomialMap x) (hv : PolynomialMap v)
    {f : W → F} (hf : ∀ w, HasDerivAt (fun t : ℝ => A (x w + t • v w)) (f w) 0) :
    PolynomialMap f := by
  obtain ⟨B,hB,eB⟩ := poly_slope p
  have he (w : W) : B (0,x w,v w) = f w :=
    (poly_slope_at_zero hB eB _ _).unique (hf w)
  rw [← funext he]
  exact hB.comp ((PolynomialMap.const _).pair (hx.pair hv))

end QINilpotent.PaperI.Scaling
