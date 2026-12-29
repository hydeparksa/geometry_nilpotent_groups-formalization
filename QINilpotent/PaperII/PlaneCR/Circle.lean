module

public import QINilpotent.PaperII.PlaneCR.Uniqueness

/-! The Cauchy integral on one fixed circle. Its kernel is bounded
on the integration interval for every interior point, and the
integral of arbitrary integrable boundary data is holomorphic. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneCR
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Graph
open Complex

variable {R : ℝ} {z : ℂ} {f : ℂ → ℂ}

noncomputable def angles : Set ℝ := Icc 0 (2*Real.pi)

noncomputable def kernel (R : ℝ) (z : ℂ) (t : ℝ) :=
  (2 * Real.pi * I : ℂ)⁻¹ * (deriv (circleMap 0 R) t * (circleMap 0 R t - z)⁻¹)

noncomputable def extension (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  ∫ t in angles, kernel R z t * f (circleMap 0 R t)

theorem inside (p : 0 < R) (h : z ∈ ball (0:ℂ) R) : z ∉ sphere (0:ℂ) |R| := by
  rw [abs_of_pos p]
  exact fun q => (Metric.mem_ball.mp h).ne (mem_sphere.mp q)

theorem kernel_cont (p : 0 < R) (h : z ∈ ball (0:ℂ) R) :
    Continuous (kernel R z) := by
  have n (t) : circleMap 0 R t - z ≠ 0 :=
    sub_ne_zero.mpr (fun e => inside p h (e ▸ circleMap_mem_sphere' 0 R t))
  unfold kernel
  simp only [deriv_circleMap]
  have c := continuous_circleMap 0 R
  exact continuous_const.mul ((c.mul continuous_const).mul
    ((c.sub continuous_const).inv₀ n))

theorem cauchy (R : ℝ) (f : ℂ → ℂ) :
    extension R f = fun z =>
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ w in C(0,R), (w-z)⁻¹ • f w := by
  funext z
  rw [circleIntegral_def_Icc,← integral_smul]
  simp only [extension,kernel,angles,smul_eq_mul,mul_assoc]

theorem extend_eq (d : DifferentiableOn ℂ f (closedBall 0 R)) (h : z ∈ ball 0 R) :
    extension R f z = f z := by
  rw [cauchy]
  exact (d.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul h

theorem analytic (p : 0 < R) (a : CircleIntegrable f 0 R) :
    AnalyticOnNhd ℂ (extension R f) (ball 0 R) := by
  rw [cauchy]
  refine DifferentiableOn.analyticOnNhd (fun w h => ?_) isOpen_ball
  exact ((hasDerivAt_circleIntegral_sub_inv_smul a (inside p h)).differentiableAt.const_smul
    (2 * Real.pi * I : ℂ)⁻¹).differentiableWithinAt

end QINilpotent.PaperII.PlaneCR
