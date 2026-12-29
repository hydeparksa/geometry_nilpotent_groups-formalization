module

public import QINilpotent.PaperII.Graph.Flat

/-! Restricting a test function and a Lipschitz map to
a horizontal flat. Their derivatives are the prescribed horizontal
fields and blocks. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {v w u : V} {J : V →L[ℝ] V} {x : G} {ξ η : V →L[ℝ] ℝ}
    {B : G ≃ G} {k l : ℝ≥0} {A : V →ₗ[ℝ] V}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsHaarMeasure μ] [SecondCountableTopology G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E →L[ℝ] V}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsAddHaarMeasure ν] {β : E → ℝ} {a : G → ℝ}

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sheet_smooth (law : smoothLaw e) {χ : G → ℝ} (h : smooth e χ)
    (T : E →L[ℝ] V) (x : G) : ContDiff ℝ ∞ (χ ∘ sheet e i T x) :=
  (law.translate h x).comp (i.toContinuousLinearMap.comp T).contDiff

omit [FiniteDimensional ℝ L] [LocallyCompactSpace G]
    [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Flat.field (p : Flat e i T) (law : smoothLaw e) {χ : G → ℝ} (h : smooth e χ)
    (x : G) (s t : E) :
    fderiv ℝ (χ ∘ sheet e i T x) s t = Weak.field e (i (T t)) χ (sheet e i T x s) := by
  have sm := sheet_smooth (i := i) law h T x
  have d := (sm.differentiable (by simp) s).hasFDerivAt.hasLineDerivAt t
  unfold HasLineDerivAt at d
  simp only [Function.comp_apply,p.line law] at d
  exact d.unique (field_zero law h _ _)

noncomputable def project (H : Stratified e D i c) (B : G ≃ G) (J : V →L[ℝ] V)
    (T : E →L[ℝ] V) (x : G) := J ∘ H.horizontal.p ∘ B ∘ sheet e i T x

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MeasurableSpace E] [BorelSpace E] in
theorem Flat.project_lip (p : Flat e i T) (H : Stratified e D i c)
    (hf : LipschitzWith k B) (J : V →L[ℝ] V) (x : G) :
    ∃ K : ℝ≥0, LipschitzWith K (project H B J T x) := by
  obtain ⟨_,u⟩ := p.lip H x
  obtain ⟨_,q⟩ := H.horizontal.proj_lip
  exact ⟨_,J.lipschitzWith.comp (q.comp (hf.comp u))⟩

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Flat.block (p : Flat e i T) (hf : LipschitzWith k B) {s : E}
    (m : blockAt H.horizontal B (sheet e i T x s) A)
    (dx : DifferentiableAt ℝ (project H B J T x) s) (t : E) :
    fderiv ℝ (project H B J T x) s t = J (A (T t)) := by
  have d := dx.hasFDerivAt.hasLineDerivAt t
  unfold HasLineDerivAt at d
  have a : pansuAt D B (sheet e i T x s) := by
    obtain ⟨M,lim,_,_⟩ := m
    exact ⟨M,lim,lim.continuous hf.locallyLipschitz⟩
  have u := J.hasFDerivAt.comp_hasDerivAt 0 (H.block_deriv a (T t))
  rw [← (compatible hf.locallyLipschitz m).1]
  simp only [project,Function.comp_apply,p.line H.smooth] at d
  exact d.unique u

end QINilpotent.PaperII.Graph
