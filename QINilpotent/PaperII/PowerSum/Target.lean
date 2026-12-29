module

public import QINilpotent.PaperII.PowerSum.Powers

/-! A branch difference has horizontal derivative in the
parameter space. Its projection is entire on each commuting plane. -/
@[expose] public section
namespace QINilpotent.PaperII.PowerSum
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}
    {y : V} {A : E →ₗ[ℝ] E} {B : Branch H X R}
    {T : ℂ →L[ℝ] V} {ℓ : E →L[ℝ] ℂ}
open Complex Separation Graph

theorem branch_deriv (p : Flat e i T) (B : Branch H X R) (x : G) (z : ℂ) :
    HasFDerivAt (fun w => B.P (sheet e i T x w))
      ((gradient e B.P (sheet e i T x z)).comp (linear i T)) z := by
  have b := Weak.smoothLaw.translate H.smooth B.value.smooth (sheet e i T x z)
  have d : HasFDerivAt (fun w => linear i T w - linear i T z) (linear i T) z :=
    (linear i T).hasFDerivAt.sub_const _
  have f := (b.differentiable (by simp) _).hasFDerivAt.comp z d
  rw [sub_self] at f
  refine f.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  rw [Function.comp_apply,← map_sub]
  change _ = B.P (sheet e i T (sheet e i T x z) (w-z))
  rw [PlaneCR.add p H.smooth,add_sub_cancel]

theorem target (p : Flat e i T) (c : Compatible X T ℓ) (A B : Branch H X R) (x : G) :
    AnalyticOnNhd ℂ (fun w => ℓ (A.P (sheet e i T x w) - B.P (sheet e i T x w))) univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  intro z _
  apply DifferentiableAt.differentiableWithinAt
  have t := ℓ.hasFDerivAt.comp z ((branch_deriv p A x z).sub (branch_deriv p B x z))
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨t.differentiableAt,?_⟩
  let y := sheet e i T x z
  have d (w : ℂ) : gradient e A.P y (i (T w)) - gradient e B.P y (i (T w)) =
      X (A.Q y - B.Q y) (T w) := by
    have a := A.identity y
    have b := B.identity y
    rw [diff_smooth H.smooth i A.value.smooth] at a
    rw [diff_smooth H.smooth i B.value.smooth] at b
    rw [map_sub]
    simpa only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,LinearMap.sub_apply,
      LinearMap.add_apply,add_sub_add_right_eq_sub] using
      congrArg (fun f : V →ₗ[ℝ] E => f (T w)) (congrArg₂ (· - ·) a b)
  simp only [Function.comp_def,Pi.sub_apply] at t
  rw [t.fderiv]
  change ℓ (gradient e A.P y (i (T I)) - gradient e B.P y (i (T I))) =
    I • ℓ (gradient e A.P y (i (T 1)) - gradient e B.P y (i (T 1)))
  rw [d,d,c _]

end QINilpotent.PaperII.PowerSum
