module

public import QINilpotent.PaperII.Energy.Zoom

/-! Throughout the estimates we fix both Lipschitz bounds and a
subgroup of allowed horizontal blocks. This class is stable under zoom. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {r s : ℝ}

structure Admissible (μ : Measure G) (P : Horizontal e D V) (M : Subgroup (V ≃ₗ[ℝ] V))
    (K J : ℝ≥0) (B : G ≃ G) : Prop where
  lip : LipschitzWith K B
  inv : LipschitzWith J B.symm
  degree : hasDegree μ e D B 1
  blocks : blocksIn μ P M B

omit [IsIsometricSMul G G] in
theorem quasi_delta (D : Dilations G) (μ : Measure G) [IsHaarMeasure μ] (hr : 0 < r) :
    QuasiMeasurePreserving (D.δ r) μ μ := by
  have : IsHaarMeasure (μ.map (D.δ r)) := (D.δ r).isHaarMeasure_map μ
    (D.continuous hr) (D.symm_continuous hr)
  refine ⟨(D.continuous hr).measurable.aemeasurable,?_⟩
  rw [isMulLeftInvariant_eq_smul_of_regular (μ.map (D.δ r)) μ]
  exact AbsolutelyContinuous.rfl.smul_left _

variable {H μ}

theorem Admissible.dilate (h : Admissible μ H.horizontal M K J B) (hr : 0 < r) :
    Admissible μ H.horizontal M K J (zoom D B r) := by
  have lip := zoom_lip D h.lip hr
  have inv : LipschitzWith J (zoom D B r).symm := zoom_lip D h.inv hr
  refine ⟨lip,inv,?_,?_⟩
  · obtain ⟨x,hx⟩ := ((quasi_delta D μ hr).ae (H.ae_pansu μ h.lip.locallyLipschitz)).exists
    have pos := (orientation_at H μ h.lip h.inv hx).mp h.degree
    obtain ⟨A,hx,c⟩ := hx
    apply (orientation_at H μ lip inv (x := x) ⟨A,zoom_limit H hr hx,c⟩).mpr
    rwa [Stratified.signed,zoom_pansu H B hr]
  · filter_upwards [(quasi_delta D μ hr).ae h.blocks] with x hx
    obtain ⟨a,ha,A,d,gr,hb⟩ := hx
    exact ⟨a,ha,A,zoom_limit H hr d,gr,hb⟩

end QINilpotent.PaperII.Energy
