module

public import QINilpotent.PaperII.PlaneCR.Measurable

/-! Weak Cauchy–Riemann equations give holomorphic representatives
on almost all translated discs. We first use the Cauchy formula for
the pairing, then identify the representing integrable functions. -/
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

theorem CR.cauchy (h : CR μ e i T W m) (H : Stratified e D i c) (p : Flat e i T)
    (a : Measurable m) (l : Integrable m μ) (b : Room e i T U W R)
    (r : 0 < R) (o : IsOpen U) (t : z ∈ ball (0:ℂ) R) :
    ∀ᵐ x ∂μ, x ∈ U → m (sheet e i T x z) = representative e i T m R x z := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  refine agree (e := e) o (moved l e i T z) (boundary_int e i T a l r t).integral_prod_left
    (fun φ => ?_)
  exact (extend_eq (h.pair H p l b φ) t).symm.trans (interchange e i T a l r t φ).symm

def Represented (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (m : G → ℂ) (R : ℝ) (x : G) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 R) ∧
    ∀ᵐ z ∂volume.restrict (ball (0:ℂ) R), m (sheet e i T x z) = f z

theorem CR.of_measurable (h : CR μ e i T W m) (H : Stratified e D i c) (p : Flat e i T)
    (a : Measurable m) (l : Integrable m μ) (b : Room e i T U W R) (r : 0 < R) (o : IsOpen U) :
    ∀ᵐ x ∂μ, x ∈ U → Represented e i T m R x := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  have d : ∀ᵐ x ∂μ, ∀ᵐ z ∂volume.restrict (ball (0:ℂ) R),
      x ∈ U → m (sheet e i T x z) = representative e i T m R x z := by
    apply (ae_ae_comm (p := fun x z => x ∈ U →
      m (sheet e i T x z) = representative e i T m R x z) ?_).mpr
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z t
      exact h.cauchy H p a l b r o t
    exact (o.measurableSet.preimage measurable_fst).imp
      (measurableSet_eq_fun (a.comp (action_cont e i T).measurable)
        (representative_measurable e i T a R))
  filter_upwards [d,circle e i T a l R] with x g q t
  exact ⟨_,analytic r q,g.mono fun _ y => y t⟩

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [IsTopologicalGroup G]
    [IsHaarMeasure μ] [IsIsometricSMul G G] [BorelSpace G] [LocallyCompactSpace G]
    [FiniteDimensional ℝ L] in
theorem CR.congr (h : CR μ e i T W m) (t : m =ᵐ[μ] n) : CR μ e i T W n := by
  intro φ
  have eq (g : G → ℝ) : (∫ x, g x • n x ∂μ) = ∫ x, g x • m x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [t] with x hx using congrArg (g x • ·) hx.symm
  rw [eq,eq,h φ]

theorem CR.representation (h : CR μ e i T W m) (H : Stratified e D i c) (p : Flat e i T)
    (l : Integrable m μ) (b : Room e i T U W R) (r : 0 < R) (o : IsOpen U) :
    ∀ᵐ x ∂μ, x ∈ U → Represented e i T m R x := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  have a := l.aestronglyMeasurable
  have v := a.ae_eq_mk
  have d := (h.congr v).of_measurable H p a.stronglyMeasurable_mk.measurable (l.congr v) b r o
  filter_upwards [d,on_planes e i T R v] with x k t y
  obtain ⟨f,s,u⟩ := k y
  refine ⟨f,s,?_⟩
  filter_upwards [t,u] with z eq v using eq.trans v

end QINilpotent.PaperII.PlaneCR
