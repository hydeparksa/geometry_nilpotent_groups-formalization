module

public import QINilpotent.PaperII.PowerSum.Identity

/-! The power sums of a finite signed fibre satisfy the
Cauchy–Riemann equations. Hence the mass of its distinguished
branch is stationary in every direction of the plane. -/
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
    [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {x y : G} {z u : ℂ} {s U W K : Set G} {R : ℝ} {a : G → ℝ}
variable [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {m : ℕ → G → ℂ} {n : G → ℂ}
    {ι : Type*} [Countable ι] {j : ι} {b : ι → G → ℂ}
open Graph

theorem stationary (H : Stratified e D i c) (p : Flat e i T) (o : IsOpen W)
    (l : ∀ k, Integrable (m k) μ) (d : ∀ k, CR μ e i T W (m k))
    (f : ∀ a x, AnalyticOnNhd ℂ (fun z => b a (sheet e i T x z)) univ)
    (h : ∀ᵐ y ∂μ, Matches (fun a => b a y) j (fun k => m k y) (n y))
    (g : Integrable n μ) (φ : Test e W) (u : ℂ) :
    (∫ y, field e (i (T u)) φ.val y • n y ∂μ) = 0 := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  obtain ⟨U,w,s,R,r,t⟩ := room e i T o (test_compact φ) (test_support φ)
  let ψ : Test e U := ⟨φ.val,test_smooth φ,test_compact φ,s⟩
  refine PlaneCR.stationary H p r w g ?_ ψ u
  have a : ∀ᵐ x ∂μ, ∀ k, x ∈ U → Represented e i T (m k) R x :=
    ae_all_iff.mpr fun k => (d k).representation H p (l k) t r w
  filter_upwards [a,on_planes e i T R h] with x v q hx
  choose F ha eF using fun k => v k hx
  refine constant (b := fun a z => b a (sheet e i T x z)) (j := j) r
    (fun a => (f a x).mono (subset_univ _)) ha ?_
  filter_upwards [q,ae_all_iff.mpr eF] with z hz cz
  rwa [← show (fun k => m k (sheet e i T x z)) = (fun k => F k z) from funext cz]

end QINilpotent.PaperII.PowerSum
