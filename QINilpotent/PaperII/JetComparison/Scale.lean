module

public import QINilpotent.PaperII.JetComparison.Normal

/-! For the displacement compare the map with the dilation at the
source centre. Only the source is rescaled in this comparison. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}

def chartMap (D : Dilations G) (F : G → G) (r : ℝ) (g y : G) :=
  g⁻¹ * F (g * D.δ r y)

omit [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] in
theorem chart_cont (D : Dilations G) (hf : Continuous F) (hr : 0 < r) (g : G) :
    Continuous (chartMap D F r g) :=
  continuous_const.mul (hf.comp (continuous_const.mul (D.continuous hr)))

omit [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem chart_log (D : Dilations G) (e : ExpChart G L) (F : G → G) (r : ℝ) (g y : G) :
    logDiff e (D.δ r) (chartMap D F r g) y = Stratified.displacement e F (g * D.δ r y) := by
  simp only [logDiff,Stratified.displacement,chartMap,mul_inv_rev,mul_assoc]

theorem chart_mean (hf : Continuous F) (hr : 0 < r) (g x : G) :
    φ.mean H (chartMap D F r g) 1 x = g⁻¹ * φ.mean H F r (g * D.δ r x) := by
  have ct : Continuous (fun y => F (g * D.δ r x * D.δ r y)) :=
    hf.comp (continuous_const.mul (D.continuous hr))
  simpa only [Mollifier.mean,chartMap,delta_one H,map_mul,mul_assoc] using!
    H.central.centre_left μ (Weak.test_cont φ.test) (Weak.test_compact φ.test) φ.mass ct g⁻¹

theorem chart_jacobian (hf : Continuous F) (hr : 0 < r) (g : G) :
    Weak.jacobian e (φ.mean H (chartMap D F r g) 1) 1 =
      (Weak.jacobian e (φ.mean H F r) g).comp (D.linear e r) := by
  have a := (φ.smooth_at_scale H hf hr).hasJacobian H.smooth g
  have d := (φ.smooth_at_scale H (chart_cont D hf hr g) zero_lt_one).hasJacobian H.smooth 1
  apply d.unique
  have h : HasFDerivAt (fun z => e.exp.symm ((φ.mean H F r g)⁻¹ *
      φ.mean H F r (g * e.exp z))) (Weak.jacobian e (φ.mean H F r) g) (D.linear e r 0) := by
    rw [map_zero]; exact a
  simpa only [chart_mean φ H hf hr,one_mul,map_one,mul_one,mul_inv_rev,inv_inv,mul_assoc,
    mul_inv_cancel_left,Function.comp_def,D.linear_exp e hr] using!
    h.comp 0 (D.linear e r).hasFDerivAt

noncomputable def scaleError (F : G → G) (r : ℝ) (g : G) :=
  max ‖Stratified.displacement e (φ.mean H F r) g‖
    ‖(Weak.jacobian e (φ.mean H F r) g - ContinuousLinearMap.id ℝ L).comp (D.linear e r)‖

theorem chart_error (hf : Continuous F) (hr : 0 < r) (g : G) :
    scaleError φ H F r g ≤ dist (origin φ H (chartMap D F r g)) (origin φ H (D.δ r)) := by
  have eq : origin φ H (D.δ r) = (0,D.linear e r,0) := by
    rw [Dilations.linear,dite_eq_left hr]
    exact origin_hom φ H (D.δ r).toMonoidHom (D.continuous hr)
  rw [eq,origin,chart_mean φ H hf hr,map_one,mul_one,chart_jacobian φ H hf hr,
    Prod.dist_eq,Prod.dist_eq,dist_zero_right,dist_eq_norm]
  exact max_le_max le_rfl (le_max_left _ _)

end QINilpotent.PaperII.Energy
