module

public import QINilpotent.PaperI.HessianLog.Actual

/-! Arithmetic for derivatives in all moments, including a bilinear expression. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {Ω M : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {a b x y : Ω → M} {f g : ℝ → Ω → M}

theorem rate_add (u : Rate μ f a x) (v : Rate μ g b y) :
    Rate μ (fun t ω => f t ω + g t ω) (fun ω => a ω + b ω) (fun ω => x ω + y ω) :=
  (u.pair v).linear (LinearMap.fst ℝ M M + LinearMap.snd ℝ M M)

theorem rate_sub (u : Rate μ f a x) (v : Rate μ g b y) :
    Rate μ (fun t ω => f t ω - g t ω) (fun ω => a ω - b ω) (fun ω => x ω - y ω) :=
  (u.pair v).linear (LinearMap.fst ℝ M M - LinearMap.snd ℝ M M)

omit [FiniteDimensional ℝ M] in
theorem bilinear_deriv (B : M →ₗ[ℝ] Dual ℝ M) (a b x y : M) :
    HasDerivAt (fun t : ℝ => B (a + t • x) (b + t • y)) (B x b + B a y) 0 := by
  have t := hasDerivAt_id' (0:ℝ)
  have he := ((t.mul_const (B x b)).const_add (B a b)).add
    (t.mul ((t.mul_const (B x y)).const_add (B a y)))
  simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    zero_mul,one_mul,add_zero] using! he

theorem rate_bilinear (u : Rate μ f a x) (v : Rate μ g b y) (B : M →ₗ[ℝ] Dual ℝ M) :
    Rate μ (fun t ω => B (f t ω) (g t ω)) (fun ω => B (a ω) (b ω))
      (fun ω => B (x ω) (b ω) + B (a ω) (y ω)) := by
  have q : PolynomialMap (fun p : M × M => B p.1 p.2) :=
    (PolynomialMap.linear (LinearMap.fst ℝ M M)).bilinear
      (PolynomialMap.linear (LinearMap.snd ℝ M M)) B
  exact (u.pair v).chain q (Eventually.of_forall fun ω => bilinear_deriv B _ _ _ _)

end QINilpotent.PaperI.Powers
