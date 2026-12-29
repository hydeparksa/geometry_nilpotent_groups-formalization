module

public import QINilpotent.PaperI.VelocityLimits.Products

/-! The difference quotient of a polynomial extends polynomially across zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E → F}

theorem poly_slope (p : PolynomialMap A) :
    ∃ B : ℝ × E × E → F, PolynomialMap B ∧
      ∀ (t : ℝ) (x v : E), A (x + t • v) - A x = t • B (t,x,v) := by
  induction p with
  | const a => exact ⟨_, .const 0, by simp⟩
  | add _ _ h k =>
    obtain ⟨B,hB,eB⟩ := h
    obtain ⟨C,hC,eC⟩ := k
    exact ⟨_,hB.add hC,fun t x v => by rw [add_sub_add_comm,eB,eC,smul_add]⟩
  | @factor l g pg h =>
    obtain ⟨B,hB,eB⟩ := h
    have pt : PolynomialMap (fun x : ℝ × E × E => x.1) :=
      .linear (LinearMap.fst ℝ ℝ (E × E))
    have px : PolynomialMap (fun x : ℝ × E × E => x.2.1) :=
      (PolynomialMap.linear (LinearMap.snd ℝ ℝ (E × E))).map (LinearMap.fst ℝ E E)
    have pv : PolynomialMap (fun x : ℝ × E × E => x.2.2) :=
      (PolynomialMap.linear (LinearMap.snd ℝ ℝ (E × E))).map (LinearMap.snd ℝ E E)
    refine ⟨_, ((px.map l).smul hB).add ((pv.map l).smul (pg.comp (px.add (pt.smul pv)))),
      fun t x v => ?_⟩
    dsimp only
    rw [map_add,map_smul,add_smul,smul_add,smul_comm t (l x),← eB,smul_sub,smul_assoc]
    abel

theorem poly_slope_at_zero {B : ℝ × E × E → F} (p : PolynomialMap B)
    (e : ∀ (t : ℝ) (x v : E), A (x + t • v) - A x = t • B (t,x,v)) (x v : E) :
    HasDerivAt (fun t : ℝ => A (x + t • v)) (B (0,x,v)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Continuous (fun t : ℝ => B (t,x,v)) :=
    p.continuous.comp (continuous_id.prodMk continuous_const)
  apply (tendsto_nhdsWithin_of_tendsto_nhds (h.tendsto 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add,zero_smul,add_zero,e,inv_smul_smul₀ (show t ≠ 0 from ht)]

theorem poly_slope_deriv (q : PolynomialMap A) {B : ℝ × E × E → F} (p : PolynomialMap B)
    (e : ∀ (t : ℝ) (x v : E), A (x + t • v) - A x = t • B (t,x,v)) (x v : E) :
    B (0,x,v) = fderiv ℝ A x v := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have r := ((q.smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 h
  simp only [zero_smul,add_zero] at r
  exact (poly_slope_at_zero p e x v).unique r

end QINilpotent.PaperI.Scaling
