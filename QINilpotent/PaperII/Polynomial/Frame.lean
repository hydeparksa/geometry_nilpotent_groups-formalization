module

public import QINilpotent.PaperII.Polynomial.WeightedProduct

/-! The two frames in logarithmic coordinates. The left logarithmic
differential is the inverse change of frame. Both changes respect
positive dilations. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : L → Y} {a b j : ℕ}

noncomputable def leftDeriv (e : ExpChart G L) (v : L) (p : L → Y) (x : L) :=
  field e v (p ∘ e.exp.symm) (e.exp x)

theorem chart_smooth (e : ExpChart G L) (hp : ContDiff ℝ ∞ p) :
    smooth e (p ∘ e.exp.symm) := by
  simpa only [smooth,Function.comp_def,e.exp.symm_apply_apply] using hp

theorem smooth_leftDeriv (law : smoothLaw e) (hp : ContDiff ℝ ∞ p) (v : L) :
    ContDiff ℝ ∞ (leftDeriv e v p) := (chart_smooth e hp).field law v

theorem left_at (law : smoothLaw e) (hp : ContDiff ℝ ∞ p) (v x : L) :
    HasDerivAt (fun t : ℝ => p (e.product (x,t • v))) (leftDeriv e v p x) 0 :=
  field_zero law (chart_smooth e hp) (e.exp x) v

theorem product_dilate (e : ExpChart G L) {r : ℝ} (hr : 0 < r) (x y : L) :
    e.product (D.linear e r x,D.linear e r y) = D.linear e r (e.product (x,y)) := by
  apply e.exp.injective
  simp only [ExpChart.product,e.exp.apply_symm_apply,D.linear_exp e hr,map_mul]

theorem Scales.left (h : Scales e D a b p) (law : smoothLaw e) (hp : ContDiff ℝ ∞ p)
    {v : L} (hv : ∀ r : ℝ, 0 < r → D.linear e r v = r^(j+1) • v) :
    Scales e D a (b+(j+1)) (leftDeriv e v p) := by
  intro r hr x
  let T := D.linear e r
  have eq (t : ℝ) : r^b • p (e.product (T x,t • T v)) =
      r^a • p (e.product (x,t • v)) := by
    rw [← map_smul T,product_dilate e hr,h r hr]
  have d := (left_at law hp (T v) (T x)).const_smul (r^b)
  change HasDerivAt (fun t : ℝ => r^b • p (e.product (T x,t • T v))) _ _ at d
  rw [funext eq] at d
  have res := d.unique ((left_at law hp v x).const_smul (r^a))
  have sc : leftDeriv e (T v) p (T x) = r^(j+1) • leftDeriv e v p (T x) := by
    rw [show T v = _ from hv r hr]
    exact map_smul (gradient e _ _) _ _
  rwa [sc,smul_smul,← pow_add] at res

variable (law : smoothLaw e)
include law

theorem dexp_dilate {r : ℝ} (hr : 0 < r) (x v : L) :
    e.dexp (D.linear e r x) (D.linear e r v) = D.linear e r (e.dexp x v) := by
  let T := D.linear e r
  have sm (y : L) : ContDiff ℝ ∞ (e.relative y) :=
    (ExpChart.smooth_relative law).comp (contDiff_const.prodMk contDiff_id)
  have eq : e.relative (T x) ∘ T = T ∘ e.relative x := by
    funext y
    apply e.exp.injective
    simp only [Function.comp_apply,T,e.exp_relative,D.linear_exp e hr,map_inv,map_mul]
  have d := ((sm (T x)).differentiable (by simp) _).hasFDerivAt.comp x T.hasFDerivAt
  rw [eq] at d
  have h := d.unique (T.hasFDerivAt.comp x ((sm x).differentiable (by simp) _).hasFDerivAt)
  exact congrArg (fun S : L →L[ℝ] L => S v) h

theorem frame_ordinary (hp : ContDiff ℝ ∞ p) (v x : L) :
    leftDeriv e (e.dexp x v) p x = direction v p x := by
  let f := fun y => p (e.product (x,y))
  have prod : ContDiff ℝ ∞ (fun y => e.product (x,y)) :=
    ContDiff.comp (g := e.product) law (contDiff_const.prodMk contDiff_id)
  have sm : ContDiff ℝ ∞ f := hp.comp prod
  have t : ContDiff ℝ ∞ (e.relative x) :=
    (ExpChart.smooth_relative law).comp (contDiff_const.prodMk contDiff_id)
  have d := (sm.differentiable (by simp) _).hasFDerivAt.comp x
    ((t.differentiable (by simp) _).hasFDerivAt)
  have eq : f ∘ e.relative x = p := by
    funext y
    simp [f,ExpChart.product,e.exp_relative]
  rw [eq,e.relative_self] at d
  exact congrArg (fun T : L →L[ℝ] Y => T v) (d.unique
    (hp.differentiable (by simp) x).hasFDerivAt)

end QINilpotent.PaperII.Weak
