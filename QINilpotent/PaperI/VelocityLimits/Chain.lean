module

public import QINilpotent.PaperI.VelocityLimits.Slope
public import QINilpotent.PaperI.VelocityLimits.Rate

/-! A chain rule in all moments, tested on ordinary straight lines. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → Ω → E} {h : ℝ → Ω → F} {a b v w : Ω → E} {d u : Ω → F}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] {A : E → F}

theorem Rate.chain (s : Rate μ f a v) (q : PolynomialMap A)
    (r : ∀ᵐ ω ∂μ, HasDerivAt (fun t : ℝ => A (a ω + t • v ω)) (u ω) 0) :
    Rate μ (fun i ω => A (f i ω)) (fun ω => A (a ω)) u := by
  refine ⟨s.start.mono fun _ eq => congrArg A eq,s.base.poly q,?_⟩
  obtain ⟨B,hB,eB⟩ := poly_slope q
  have t : Approaches μ (𝓝[≠] (0 : ℝ)) (fun t _ => t) (fun _ => 0) :=
    .deterministic nhdsWithin_le_nhds
  apply (t.pair ((Approaches.fixed s.base).pair s.quot) |>.poly hB).congr
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ 0 := ht
    apply Eventually.of_forall
    intro ω
    have e := eB t (a ω) (t⁻¹ • (f t ω - a ω))
    rw [smul_inv_smul₀ ne,add_sub_cancel] at e
    dsimp only
    rw [e,inv_smul_smul₀ ne]
  · filter_upwards [r] with ω hr
    exact (poly_slope_at_zero hB eB (a ω) (v ω)).unique hr

theorem Rate.poly (s : Rate μ f a v) (q : PolynomialMap A) :
    Rate μ (fun i ω => A (f i ω)) (fun ω => A (a ω))
      (fun ω => fderiv ℝ A (a ω) (v ω)) := by
  apply s.chain q
  obtain ⟨B,hB,eB⟩ := poly_slope q
  apply Eventually.of_forall
  intro ω
  rw [← poly_slope_deriv q hB eB]
  exact poly_slope_at_zero hB eB _ _

end QINilpotent.PaperI.Scaling
