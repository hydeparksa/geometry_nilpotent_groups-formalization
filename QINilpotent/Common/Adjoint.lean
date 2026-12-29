module

public import QINilpotent.Common.Homomorphism
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The adjoint action and its differential in exponential coordinates. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Filter Topology
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (e : ExpChart G L)

theorem neg (x : L) : e.exp (-x) = (e.exp x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa [e.zero] using (e.line x (-1) 1).symm

variable [IsTopologicalGroup G]

noncomputable def Ad (g : G) : L →L[ℝ] L :=
  e.logHom e (MulAut.conj g).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const)

theorem exp_Ad (g : G) (x : L) : e.exp (e.Ad g x) = g * e.exp x * g⁻¹ :=
  e.exp.apply_symm_apply _

theorem Ad_one (x : L) : e.Ad 1 x = x := by
  apply e.exp.injective
  simp [exp_Ad]

theorem Ad_mul (g h : G) (x : L) : e.Ad (g*h) x = e.Ad g (e.Ad h x) := by
  apply e.exp.injective
  simp [exp_Ad,mul_assoc]

theorem Ad_line (x : L) (t : ℝ) : e.Ad (e.exp (t • x)) x = x := by
  apply e.exp.injective
  have hc : e.exp (t • x) * e.exp x = e.exp x * e.exp (t • x) := by
    simpa only [one_smul] using (e.line x t 1).symm.trans
      ((congrArg (fun s : ℝ => e.exp (s • x)) (add_comm _ _)).trans (e.line x 1 t))
  rw [exp_Ad,hc,mul_inv_cancel_right]

noncomputable def ad : L →L[ℝ] L →L[ℝ] L :=
  fderiv ℝ (fun x => e.Ad (e.exp x)) 0

variable {e} (law : ContDiff ℝ ∞ e.product)

include law in
theorem smooth_Ad : ContDiff ℝ ∞ (fun x => e.Ad (e.exp x)) := by
  let A := fun x y => e.Ad (e.exp x) y
  have c : ContDiff ℝ ∞ (Function.uncurry A) := by
    have d := law.comp (law.prodMk (contDiff_fst (F := L)).neg)
    have eq : Function.uncurry A = e.product ∘ fun p => (e.product p,-p.1) := by
      funext p
      apply e.exp.injective
      simp only [A,Function.uncurry,Function.comp_apply,product,
        e.exp.apply_symm_apply,e.neg,exp_Ad]
    rw [eq]
    exact d
  have d := c.fderiv (g := fun _ => 0) contDiff_const (n := ∞) (by simp)
  simpa only [A,ContinuousLinearMap.fderiv] using d

include law in
theorem ad_deriv (a : L) :
    HasDerivAt (fun t : ℝ => e.Ad (e.exp (t • a))) (e.ad a) 0 := by
  have d : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const a
  have h := (smooth_Ad law).differentiable (by simp) ((0 : ℝ) • a)
  simpa only [zero_smul,ad,Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt 0 d

include law in
theorem ad_deriv_apply (a b : L) :
    HasDerivAt (fun t : ℝ => e.Ad (e.exp (t • a)) b) (e.ad a b) 0 := by
  simpa only [map_zero,add_zero] using (ad_deriv law a).clm_apply (hasDerivAt_const (0 : ℝ) b)

include law in
theorem Ad_deriv (a b : L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => e.Ad (e.exp (s • a)) b) (e.ad a (e.Ad (e.exp (t • a)) b)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (ad_deriv_apply law a (e.Ad (e.exp (t • a)) b))
  have eq (s : ℝ) : e.Ad (e.exp ((t+s) • a)) b =
      e.Ad (e.exp (s • a)) (e.Ad (e.exp (t • a)) b) := by rw [add_comm,e.line,Ad_mul]
  simpa only [zero_add,zero_smul,e.zero,Ad_one,eq] using h

end QINilpotent.ExpChart
