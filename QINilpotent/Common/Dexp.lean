module

public import QINilpotent.Common.LogVelocity

/-! The variation of an exponential line is a cocycle for the
adjoint action. Differentiating this identity gives the usual formula
for the differential of the exponential, without a series expansion. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Filter Topology
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product)

include law in
theorem dexp_cocycle (x a : L) (t h : ℝ) :
    e.dexp ((t+h) • x) ((t+h) • a) =
      e.Ad (e.exp (t • (-x))) (e.dexp (h • x) (h • a)) + e.dexp (t • x) (t • a) := by
  let q := fun (r s : ℝ) => e.relative (r • x) (r • (x + s • a))
  have unit (r : ℝ) : q r 0 = 0 := by simp [q,e.relative_self]
  have eq (s : ℝ) : q (t+h) s =
      e.product (e.Ad (e.exp (t • (-x))) (q h s),q t s) := by
    apply e.exp.injective
    simp only [product,e.exp.apply_symm_apply,exp_Ad,q,exp_relative,smul_neg,e.neg,
      add_comm t h,e.line,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  have left := (e.Ad (e.exp (t • (-x)))).hasFDerivAt.comp_hasDerivAt 0 (dexp_line law x a h)
  have lh : HasDerivAt (q (t+h)) (e.dexp ((t+h) • x) ((t+h) • a)) 0 :=
    dexp_line law x a _
  have rhs := e.product_deriv left (dexp_line law x a t)
    (by change e.Ad _ (q h 0) = _; rw [unit,map_zero]) (unit t)
  rw [funext eq] at lh
  exact lh.unique rhs

include law in
theorem dexp_variation (x a : L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => e.dexp (s • x) (s • a)) (e.Ad (e.exp (t • (-x))) a) t := by
  have zero : HasDerivAt (fun s : ℝ => e.dexp (s • x) (s • a)) a 0 := by
    have d := ((smooth_dexp law).differentiable (by simp) ((0 : ℝ) • x)).hasFDerivAt
    have h := (d.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).smul_const x)).clm_apply
      ((hasDerivAt_id' (0 : ℝ)).smul_const a)
    simpa only [one_smul,zero_smul,map_zero,zero_add,Function.comp_def,e.dexp_zero,
      ContinuousLinearMap.id_apply] using h
  have hd := (e.Ad (e.exp (t • (-x)))).hasFDerivAt.comp_hasDerivAt 0 zero
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  simpa only [dexp_cocycle law,Function.comp_def,zero_add,zero_smul,map_zero,sub_zero,
    add_sub_cancel_right] using hd

end QINilpotent.ExpChart
