module

public import QINilpotent.PaperII.Weak.Chart
public import QINilpotent.Common.InverseDexp

/-! Left trivialisation of the full differential of a smooth map.
The formula in exponential coordinates gives smoothness, while the
definition by recentring gives covariance and the chain rule. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff


variable {G L Z : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} (law : smoothLaw e) {F : G → G}

def smoothMap (e : ExpChart G L) (F : G → G) : Prop := smooth e (e.exp.symm ∘ F)

noncomputable def jacobian (e : ExpChart G L) (F : G → G) (x : G) :=
  gradient e (fun y => e.exp.symm ((F x)⁻¹ * F y)) x

theorem smoothMap.continuous (h : smoothMap e F) : Continuous F := by
  have a : Continuous (e.exp.symm ∘ F) := smooth.continuous h
  simpa only [Function.comp_def,e.exp.apply_symm_apply] using e.exp.continuous.comp a

variable (hf : smoothMap e F)
include law hf

theorem smoothMap.relative (x : G) :
    smooth e (fun y => e.exp.symm ((F x)⁻¹ * F y)) := by
  have h := ContDiff.comp (ExpChart.smooth_relative law)
    ((contDiff_const (c := e.exp.symm (F x))).prodMk (show ContDiff ℝ ∞ _ from hf))
  simpa only [smooth,Function.comp_def,Function.uncurry,ExpChart.relative,
    e.exp.apply_symm_apply] using! h

theorem smoothMap.hasJacobian (x : G) :
    HasFDerivAt (fun u => e.exp.symm ((F x)⁻¹ * F (x * e.exp u))) (jacobian e F x) 0 :=
  ((law.translate (hf.relative law x) x).differentiable (by simp) _).hasFDerivAt

theorem smoothMap.formula (x : G) :
    jacobian e F x = (e.dexp (e.exp.symm (F x))).comp (gradient e (e.exp.symm ∘ F) x) := by
  have h : ContDiff ℝ ∞ (e.relative (e.exp.symm (F x))) :=
    (ExpChart.smooth_relative law).comp (contDiff_const.prodMk contDiff_id)
  have d := ((law.translate (show smooth e (e.exp.symm ∘ F) from hf) x).differentiable
    (by simp) 0).hasFDerivAt
  have eq := (h.differentiable (by simp) _).hasFDerivAt.comp 0 d
  simp only [Function.comp_def,e.zero,mul_one] at eq
  apply (hf.hasJacobian law x).unique
  simpa only [ExpChart.relative,e.exp.apply_symm_apply] using! eq

theorem smoothMap.smooth_jacobian : smooth e (jacobian e F) := by
  have ht : smooth e (e.exp.symm ∘ F) := hf
  have eq : jacobian e F = fun x =>
      (e.dexp (e.exp.symm (F x))).comp (gradient e (e.exp.symm ∘ F) x) := funext (hf.formula law)
  rw [eq]
  exact ((ExpChart.smooth_dexp law).comp ht).clm_comp (ht.gradient law)

theorem smoothMap.chain {f : G → Z} (h : smooth e f) (x : G) :
    gradient e (f ∘ F) x = (gradient e f (F x)).comp (jacobian e F x) := by
  let k := fun u => e.exp.symm ((F x)⁻¹ * F (x * e.exp u))
  have hk : k 0 = 0 := by simp [k,e.zero,e.exp.symm_apply_eq.mpr e.zero.symm]
  have d := ((law.translate h (F x)).differentiable (by simp) (k 0)).hasFDerivAt
  have a := d.comp 0 (hf.hasJacobian law x)
  rw [hk] at a
  simpa only [k,gradient,Function.comp_def,e.exp.apply_symm_apply,mul_inv_cancel_left] using! a.fderiv

omit law hf in
theorem jacobian_hom (e : ExpChart G L) (A : G →* G) (ha : Continuous A) (x : G) :
    jacobian e A x = e.logHom e A ha := by
  unfold jacobian gradient
  simp only [map_mul,inv_mul_cancel_left]
  exact (e.logHom e A ha).hasFDerivAt.fderiv

end QINilpotent.PaperII.Weak
