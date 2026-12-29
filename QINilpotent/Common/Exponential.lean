module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup

/-! Exponential coordinates for the normal-closure argument, Paper II §2.

Only differentiability of the product at the origin is needed. The derivative
there is forced by the two unit laws. In particular the product limit below
does not rely on a formula for the BCH coefficients. -/
@[expose] public section
namespace QINilpotent
open Filter Topology

structure ExpChart (G L : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] where
  exp : L ≃ₜ G
  zero : exp 0 = 1
  line : ∀ (v : L) (s t : ℝ), exp ((s + t) • v) = exp (s • v) * exp (t • v)
  smooth : DifferentiableAt ℝ (fun p : L × L => exp.symm (exp p.1 * exp p.2)) 0

namespace ExpChart
variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (e : ExpChart G L)

theorem nat_pow (x : L) (n : ℕ) : e.exp x ^ n = e.exp ((n : ℝ) • x) := by
  induction n with
  | zero => simp [e.zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, e.line, one_smul]

def product (p : L × L) := e.exp.symm (e.exp p.1 * e.exp p.2)

theorem product_derivative (x y : L) : fderiv ℝ e.product 0 (x,y) = x + y := by
  let d := fderiv ℝ e.product 0
  have hd : HasFDerivAt e.product d 0 := e.smooth.hasFDerivAt
  have unit (i : L →L[ℝ] L × L) (h : ∀ a, e.product (i a) = a) (a : L) : d (i a) = a := by
    have H : HasFDerivAt e.product d (i 0) := by rw [map_zero]; exact hd
    have hi := H.comp 0 i.hasFDerivAt
    rw [show e.product ∘ i = id from funext h] at hi
    have hi' := hi.unique (hasFDerivAt_id (𝕜 := ℝ) (0 : L))
    change (d.comp i) a = a
    rw [hi']
    rfl
  have hx : d (x,0) = x :=
    unit (ContinuousLinearMap.inl ℝ L L) (fun a => by simp [product, e.zero]) x
  have hy : d (0,y) = y :=
    unit (ContinuousLinearMap.inr ℝ L L) (fun a => by simp [product, e.zero]) y
  change d (x,y) = _
  rw [show (x,y) = (x, (0 : L)) + (0,y) by simp, map_add, hx, hy]

theorem trotter (x y : L) :
    Tendsto (fun n : ℕ => (e.exp ((n : ℝ)⁻¹ • x) * e.exp ((n : ℝ)⁻¹ • y)) ^ n)
      atTop (𝓝 (e.exp (x + y))) := by
  let i := ContinuousLinearMap.toSpanSingleton ℝ (x,y)
  have hd : HasFDerivAt e.product (fderiv ℝ e.product 0) (i 0) := by
    rw [map_zero]
    exact e.smooth.hasFDerivAt
  have h : HasDerivAt (fun r : ℝ => e.product (r • x, r • y)) (x+y) 0 := by
    have h' := (hd.comp 0 i.hasFDerivAt).hasDerivAt
    rw [show (fderiv ℝ e.product 0).comp i 1 = x+y from by
          simp [i, e.product_derivative]] at h'
    exact h'
  have lim := h.tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have unit : e.product (0,0) = 0 := by
    simp [product, e.zero, show e.exp.symm 1 = 0 from e.exp.symm_apply_eq.mpr e.zero.symm]
  simp only [Function.comp_def, zero_add, inv_inv, zero_smul, unit, sub_zero] at lim
  have hp (a b : L) (n : ℕ) : (e.exp a * e.exp b) ^ n = e.exp ((n : ℝ) • e.product (a,b)) := by
    rw [← e.nat_pow]
    simp [product]
  simp only [hp]
  simpa only [product, Function.comp_def, e.exp.symm_apply_apply] using
    (e.exp.continuous.tendsto (x+y)).comp lim

end ExpChart
end QINilpotent
