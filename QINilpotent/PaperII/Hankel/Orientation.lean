module

public import QINilpotent.PaperII.Hankel.Fibre

/-! The positively oriented part of a projection is
admissible if one has a countable separating family satisfying
the same Cauchy–Riemann equations in its target coordinates. -/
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
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K A : Set G} {r : G → ℝ} {M : ℝ}
variable {ι : Type*} [Countable ι] {a : ι → G → ℂ} {T : ℂ →L[ℝ] V}

omit [Countable ι] in
theorem signed_profile (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (o : ∀ᵐ x ∂μ, x ∈ s ↔ 0 < signed e D F x)
    (k : IsCompact (closure U)) (b : Separating a) :
    ∀ᵐ y ∂μ, Profile (fun v n => PowerSum.weight F U (signed e D F)
      (fun x => a v x ^ n) y) (Area.count F (signed e D F) (s ∩ U) y) := by
  let r := signed e D F
  have t := Area.avoid D l k ((j.and o).mono fun _ d _ => d)
  filter_upwards [t,Area.finite H l j k] with y q f
  have z : Area.preimages F (s ∩ U) y = Area.preimages F (positive r ∩ U) y := by
    ext x
    exact ⟨fun h => ⟨⟨(q x h.1.2 h.2).2.mp h.1.1,h.1.2⟩,h.2⟩,
      fun h => ⟨⟨(q x h.1.2 h.2).2.mpr h.1.1,h.1.2⟩,h.2⟩⟩
  rw [Area.count,Area.total,z]
  exact profile b f (fun x h d => (q x h d).1)

theorem orientation (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet s)
    (o : ∀ᵐ x ∂μ, x ∈ s ↔ 0 < signed e D F x)
    (p : Flat e i T) (v : Function.Surjective T)
    (b : Separating a) (c : ∀ q, LocallyLipschitz (a q))
    (d : ∀ q, ∀ᵐ x ∂μ, Admissible.diff e i (a q) x (H.cofactorField F (T I) x) =
        I • Admissible.diff e i (a q) x (H.cofactorField F (T 1) x)) :
    Law H μ F s := by
  apply PowerSum.of_span H l j m (S := univ) (Submodule.span_univ)
  intro U W w y _ φ
  obtain ⟨z,rfl⟩ := v y
  have f (q : ι) (n : ℕ) :
      CR μ e i T W (PowerSum.weight F U (signed e D F) (fun x => a q x ^ n)) := by
    simpa only [univ_inter] using PowerSum.power_CR w (Law.all H μ l) j (c q)
      (T := T) ((d q).mono fun _ t _ => t) n
  refine stationary H p w.target ?_ f (signed_profile H l j o w.compact b) ?_ φ z
  · intro q n
    exact PowerSum.integrable H l j w.source.measurableSet w.compact ((c q).continuous.pow n)
  exact ofRealCLM.integrable_comp (Area.count_integrable H l j
    (m.inter w.source.measurableSet) (PowerSum.compact w _))

end QINilpotent.PaperII.Hankel
