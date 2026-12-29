module

public import QINilpotent.Common.LieChart
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The derivative of the exponential map, transported back by left
translation. We work in the exponential chart throughout. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Filter Topology
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (e : ExpChart G L)

def relative (x y : L) := e.exp.symm ((e.exp x)⁻¹ * e.exp y)

theorem exp_relative (x y : L) :
    e.exp (e.relative x y) = (e.exp x)⁻¹ * e.exp y := e.exp.apply_symm_apply _

theorem relative_self (x : L) : e.relative x x = 0 := by
  apply e.exp.injective
  rw [exp_relative,inv_mul_cancel,e.zero]

noncomputable def dexp (x : L) := fderiv ℝ (e.relative x) x

theorem dexp_zero : e.dexp 0 = ContinuousLinearMap.id ℝ L := by
  have eq : e.relative 0 = ⇑(ContinuousLinearMap.id ℝ L) := by
    funext y
    simp [relative,e.zero]
  rw [dexp,eq,ContinuousLinearMap.fderiv]

theorem product_deriv {f g : ℝ → L} {a b : L} {t : ℝ} (hf : HasDerivAt f a t)
    (hg : HasDerivAt g b t) (uf : f t = 0) (ug : g t = 0) :
    HasDerivAt (fun s => e.product (f s,g s)) (a+b) t := by
  have H : HasFDerivAt e.product (fderiv ℝ e.product 0) (f t,g t) := by
    rw [uf,ug]
    exact e.smooth.hasFDerivAt
  simpa only [e.product_derivative,Function.comp_def] using! H.comp_hasDerivAt t (hf.prodMk hg)

variable {e} (law : ContDiff ℝ ∞ e.product)

include law in
theorem smooth_relative : ContDiff ℝ ∞ (Function.uncurry e.relative) := by
  have eq : Function.uncurry e.relative = e.product ∘ (fun p : L × L => (-p.1,p.2)) := by
    funext p
    simp [Function.uncurry,relative,product,e.neg]
  rw [eq]
  exact law.comp (contDiff_fst.neg.prodMk contDiff_snd)

include law in
theorem smooth_dexp : ContDiff ℝ ∞ e.dexp :=
  (smooth_relative law).fderiv contDiff_id (by simp)

include law in
theorem dexp_deriv {f : ℝ → L} {a : L} {t : ℝ} (hf : HasDerivAt f a t) :
    HasDerivAt (fun s => e.relative (f t) (f s)) (e.dexp (f t) a) t := by
  have h : ContDiff ℝ ∞ (e.relative (f t)) :=
    (smooth_relative law).comp (contDiff_const.prodMk contDiff_id)
  exact ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hf)

include law in
theorem dexp_line (x a : L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => e.relative (t • x) (t • (x + s • a)))
      (e.dexp (t • x) (t • a)) 0 := by
  have d : HasDerivAt (fun s : ℝ => t • (x + s • a)) (t • a) 0 := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add x).const_smul t
  simpa only [zero_smul,add_zero] using dexp_deriv law d

include law in
theorem dexp_product (x y : L) (t : ℝ) :
    let z := fun s : ℝ => e.product (x,s • y)
    e.dexp (z t) (deriv z t) = y := by
  let z := fun s : ℝ => e.product (x,s • y)
  have cd : ContDiff ℝ ∞ z := law.comp (contDiff_const.prodMk (contDiff_id.smul contDiff_const))
  have der := dexp_deriv law ((cd.differentiable (by simp) t).hasDerivAt)
  have eq (s : ℝ) : e.relative (z t) (z s) = (s-t) • y := by
    apply e.exp.injective
    simp only [exp_relative,z,product,e.exp.apply_symm_apply,mul_inv_rev,inv_mul_cancel_left,
      mul_assoc,sub_eq_neg_add,e.line,neg_smul,e.neg]
  simp only [eq] at der
  exact der.unique (by simpa using ((hasDerivAt_id' t).sub_const t).smul_const y)

end QINilpotent.ExpChart
