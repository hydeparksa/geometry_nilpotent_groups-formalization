module

public import QINilpotent.PaperII.Volume.Density
public import QINilpotent.PaperII.Mean.Regularity

/-! Locally bounded measurable fields. In particular every continuous
function of the full Pansu differential is locally integrable. This
ensures that the divergence identities define distributions. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff

variable {G E Y : Type*} [MetricSpace G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedAddCommGroup Y] {μ : Measure G}

structure LocalField (μ : Measure G) (f : G → E) : Prop where
  measurable : AEStronglyMeasurable f μ
  bound : ∀ s : Set G, IsCompact s → ∃ B, ∀ x ∈ s, ‖f x‖ ≤ B

variable {f : G → E} {g : G → Y}

theorem LocalField.integrable [BorelSpace G] [LocallyCompactSpace G] [IsLocallyFiniteMeasure μ]
    (h : LocalField μ f) : LocallyIntegrable f μ := by
  apply locallyIntegrable_iff.mpr
  intro s hs
  obtain ⟨B,hB⟩ := h.bound s hs
  exact IntegrableOn.of_bound hs.measure_lt_top h.measurable.restrict B
    ((ae_restrict_mem hs.measurableSet).mono hB)

theorem LocalField.precomp (h : LocalField μ f) {u : G → G} (hc : Continuous u)
    (hu : QuasiMeasurePreserving u μ μ) : LocalField μ (f ∘ u) := by
  refine ⟨h.measurable.comp_quasiMeasurePreserving hu,fun s hs => ?_⟩
  obtain ⟨B,hB⟩ := h.bound _ (hs.image hc)
  exact ⟨B,fun _ hx => hB _ (mem_image_of_mem u hx)⟩

theorem LocalField.postcomp [ProperSpace E] (h : LocalField μ f) {P : E → Y}
    (hc : Continuous P) : LocalField μ (P ∘ f) := by
  refine ⟨hc.comp_aestronglyMeasurable h.measurable,fun s hs => ?_⟩
  obtain ⟨B,hB⟩ := h.bound _ hs
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C,fun x hx => hC _ (mem_closedBall_zero_iff.mpr (hB x hx))⟩

theorem LocalField.pair (h : LocalField μ f) (k : LocalField μ g) :
    LocalField μ (fun x => (f x,g x)) := by
  refine ⟨h.measurable.prodMk k.measurable,fun s hs => ?_⟩
  obtain ⟨B,hB⟩ := h.bound _ hs
  obtain ⟨C,hC⟩ := k.bound _ hs
  exact ⟨max B C,fun x hx => max_le_max (hB x hx) (hC x hx)⟩

theorem HaarDensity.localField {u : G → G} {w : G → ℝ} (h : HaarDensity μ u w) :
    LocalField μ w := by
  obtain ⟨a,b,ha,hb⟩ := h.bounds
  refine ⟨h.measurable.aestronglyMeasurable,fun s _ => ⟨b,fun x _ => ?_⟩⟩
  rw [Real.norm_of_nonneg (h.pos _).le]
  exact (hb x).2

variable {L V : Type*} [Group G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] [FiniteDimensional ℝ V] {F : G → G}

include H in
theorem Stratified.pansu_field (hf : LocallyLipschitz F) : LocalField μ (pansu e D F) := by
  refine ⟨H.pansu_measurable μ hf,fun s hs => ?_⟩
  obtain ⟨B,_,hB⟩ := H.pansu_bound μ hf hs
  exact ⟨B,hB⟩

end QINilpotent.PaperII
