module

public import QINilpotent.PaperII.PlaneCR.Invariant

/-! Differentiate the constant pairing at the origin. This
recovers the weak vanishing of every derivative in the plane,
without any choice of simultaneous representatives on different planes. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneCR
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Graph
open Complex

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {x y : G} {z u : ℂ} {s U W K : Set G} {R : ℝ} {a : G → ℝ}
variable [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {m n : G → ℂ}

theorem stationary (H : Stratified e D i c) (p : Flat e i T) (r : 0 < R)
    (o : IsOpen U) (l : Integrable m μ) (f : ∀ᵐ x ∂μ, x ∈ U → Fixed e i T m R x)
    (φ : Test e U) (u : ℂ) :
    (∫ x, field e (i (T u)) φ.val x • m x ∂μ) = 0 := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  have a := l.aestronglyMeasurable
  let n := a.mk m
  have k := l.congr a.ae_eq_mk
  have b : ∀ᵐ x ∂μ, x ∈ U → Fixed e i T n R x := by
    filter_upwards [f,on_planes e i T R a.ae_eq_mk] with x g q t
    obtain ⟨w,h⟩ := g t
    refine ⟨w,?_⟩
    filter_upwards [q,h] with z d v using d.symm.trans v
  obtain ⟨v,j⟩ := fixed_pair r o a.stronglyMeasurable_mk.measurable b φ
  have c : Continuous (pair μ e i T φ.val n) :=
    continuous_iff_continuousAt.mpr fun z => (pair_deriv H p φ k z).choose_spec.1.continuousAt
  have eq : pair μ e i T φ.val n =ᶠ[𝓝 0] fun _ => v := by
    filter_upwards [ball_mem_nhds (0:ℂ) r] with z hz
    exact Measure.eqOn_open_of_ae_eq j isOpen_ball c.continuousOn continuousOn_const hz
  obtain ⟨B,hB,d⟩ := pair_deriv H p φ k 0
  have hb : B = 0 := hB.fderiv.symm.trans (eq.fderiv_eq.trans (fderiv_const_apply _))
  have h := d u
  have w : slide e i T φ.val 0 = φ.val := by ext x; simp [slide,zero]
  rw [hb,w,show (0 : ℂ →L[ℝ] ℂ) u = 0 from rfl,zero_eq_neg] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [a.ae_eq_mk] with x hx using congrArg (field e (i (T u)) φ.val x • ·) hx

end QINilpotent.PaperII.PlaneCR
