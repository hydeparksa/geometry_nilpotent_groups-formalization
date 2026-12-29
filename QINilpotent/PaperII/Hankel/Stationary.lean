module

public import QINilpotent.PaperII.Hankel.Profile

/-! Apply the analytic rank argument simultaneously to all
projections and all powers on almost every translated disc. -/
@[expose] public section
namespace QINilpotent.PaperII.Hankel
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {x y : G} {z u : ℂ} {s U W K : Set G} {R : ℝ} {a : G → ℝ}
variable [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {ι : Type*} [Countable ι] {m : ι → ℕ → G → ℂ} {n : G → ℂ}

theorem stationary (H : Stratified e D i c) (p : Flat e i T) (o : IsOpen W)
    (l : ∀ a k, Integrable (m a k) μ) (d : ∀ a k, CR μ e i T W (m a k))
    (h : ∀ᵐ y ∂μ, Profile (fun a k => m a k y) (n y))
    (g : Integrable n μ) (φ : Test e W) (u : ℂ) :
    (∫ y, field e (i (T u)) φ.val y • n y ∂μ) = 0 := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  obtain ⟨U,w,s,R,r,t⟩ := room e i T o (test_compact φ) (test_support φ)
  let ψ : Test e U := ⟨φ.val,test_smooth φ,test_compact φ,s⟩
  refine PlaneCR.stationary H p r w g ?_ ψ u
  have a : ∀ᵐ x ∂μ, ∀ b k, x ∈ U → Represented e i T (m b k) R x :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun k => (d b k).representation H p (l b k) t r w
  filter_upwards [a,on_planes e i T R h] with x v q hx
  choose F ha eF using fun b k => v b k hx
  refine constant r ha ?_
  filter_upwards [q,ae_all_iff.mpr fun b => ae_all_iff.mpr (eF b)] with z hz cz
  rwa [← show (fun b k => m b k (sheet e i T x z)) = (fun b k => F b k z)
    from funext fun b => funext (cz b)]

end QINilpotent.PaperII.Hankel
