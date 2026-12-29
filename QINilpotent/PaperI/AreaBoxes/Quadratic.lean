module

public import QINilpotent.PaperI.AreaAffine.Approximation
public import Mathlib.Algebra.QuadraticDiscriminant

/-! Positivity in the Hilbert lattice yields pointwise Cauchy–Schwarz bounds via rational tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


variable {x y z : Hilbert μ}

theorem product_nonneg (hx : All x) : 0 ≤ product x x := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [product_ae hx hx] with ω eq
  rw [eq]
  exact mul_self_nonneg _

theorem product_quadratic (hx : All x) (hy : All y) (t : ℝ) :
    0 ≤ (t*t) • product x x + (2*t) • |product x y| + product y y := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Lp.coeFn_add ((t*t) • product x x + (2*t) • |product x y|) (product y y),
    Lp.coeFn_add ((t*t) • product x x) ((2*t) • |product x y|),
    Lp.coeFn_smul (t*t) (product x x),Lp.coeFn_smul (2*t) |product x y|,
    Lp.coeFn_abs (product x y),product_ae hx hx,product_ae hx hy,product_ae hy hy]
    with ω a b c d e f g h
  simp only [a,b,c,d,e,f,g,h,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,abs_mul]
  have hs := sq_nonneg (t*|x ω| + |y ω|)
  rw [add_sq,mul_pow,sq_abs,sq_abs] at hs
  convert hs using 1
  ring

theorem quadratic_bound (hx : 0 ≤ x)
    (h : ∀ t : ℝ, 0 ≤ (t*t) • x + (2*t) • y + z) :
    ∀ᵐ ω ∂μ, |y ω| ≤ Real.sqrt (x ω) * Real.sqrt (z ω) := by
  have hr (t : ℝ) : ∀ᵐ ω ∂μ, 0 ≤ x ω * (t*t) + 2*y ω*t + z ω := by
    filter_upwards [(Lp.coeFn_nonneg _).mpr (h t),
      Lp.coeFn_add ((t*t) • x + (2*t) • y) z,Lp.coeFn_add ((t*t) • x) ((2*t) • y),
      Lp.coeFn_smul (t*t) x,Lp.coeFn_smul (2*t) y] with ω hb a b c d
    simp only [a,b,c,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hb
    convert hb using 1
    ring
  filter_upwards [(Lp.coeFn_nonneg _).mpr hx,ae_all_iff.mpr (fun q : ℚ => hr q)] with ω a b
  have hh (t : ℝ) : 0 ≤ x ω * (t*t) + 2*y ω*t + z ω :=
    Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) b
  rw [← Real.sqrt_mul a]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have hd := discrim_le_zero hh
  unfold discrim at hd
  linarith

end QINilpotent.PaperI.Areas
