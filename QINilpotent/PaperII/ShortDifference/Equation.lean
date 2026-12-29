module

public import QINilpotent.PaperII.ShortDifference.Local

/-! Weak Cauchy–Riemann equations on a commuting plane. Pairing with a moving test gives the ordinary differential equation on the parameter plane. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Weak Graph Stratified PlaneCR
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}

def WeakTwisted (μ : Measure G) (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (m r : G → ℂ) : Prop :=
  ∀ φ : Kernel e, -(∫ x, field e (i (T I)) φ.val x • m x ∂μ) -
    I • (-(∫ x, field e (i (T 1)) φ.val x • m x ∂μ)) = ∫ x, φ.val x • r x ∂μ

omit [SecondCountableTopology G] in
theorem WeakTwisted.test (w : WeakTwisted μ e i T m r) (H : Stratified e D i c)
    (p : Flat e i T) (φ : Kernel e) (l : LocallyIntegrable m μ) :
    Twisted (pair μ e i T φ.val m) (pair μ e i T φ.val r) := by
  intro z
  obtain ⟨B,h,b⟩ := local_pair_deriv H p φ l z
  refine ⟨B,h,?_⟩
  rw [b,b,pairing H p μ φ.val r]
  exact w ⟨slide e i T φ.val z,slide_smooth H.smooth (test_smooth φ) i T z,
    (test_compact φ).comp_homeomorph (Homeomorph.mulRight _),subset_univ _⟩

omit [SecondCountableTopology G] in
theorem WeakTwisted.polynomial (w : WeakTwisted μ e i T m r) (H : Stratified e D i c)
    (p : Flat e i T) (l : LocallyIntegrable m μ) (b : LocallyIntegrable r μ)
    (g : ∀ φ : Kernel e, Growth n (pair μ e i T φ.val m)) (t : PlanePoly μ e i T k r) :
    PlanePoly μ e i T (n+1) m := by
  intro u z
  refine local_vanish (e := e) D (trace_local H l T u z _) (fun φ => ?_)
  rw [← trace_pair H l]
  refine (w.test H p φ l).polynomial (g φ) (m := k) (fun v y => ?_) u z
  rw [trace_pair H b]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [t v y] with a ha using by simp [ha]

end QINilpotent.PaperII.Short
