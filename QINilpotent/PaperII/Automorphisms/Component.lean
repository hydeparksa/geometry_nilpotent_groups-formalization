module

public import QINilpotent.PaperII.Automorphisms.FirstBlock

/-! Take the identity component in the ordinary endomorphism
space of the first stratum. Only membership along continuous paths
of blocks will be used. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Cartan NormedSpace
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {A : L →L[ℝ] L}
    [FiniteDimensional ℝ V]
    {M : Subgroup (V ≃ₗ[ℝ] V)} {a : V ≃ₗ[ℝ] V} {m : ℝ}

noncomputable def operator (a : V ≃ₗ[ℝ] V) := a.toLinearMap.toContinuousLinearMap

noncomputable def operators (M : Subgroup (V ≃ₗ[ℝ] V)) : Set (V →L[ℝ] V) := operator '' (M : Set (V ≃ₗ[ℝ] V))

def ContainsComponent (M : Subgroup (V ≃ₗ[ℝ] V)) : Prop :=
  ∀ a ∈ fullGroup H.horizontal, operator a ∈
    connectedComponentIn (operators (fullGroup H.horizontal)) (ContinuousLinearMap.id ℝ V) → a ∈ M

theorem contains_full : ContainsComponent H (fullGroup H.horizontal) :=
  fun _ ha _ => ha

omit [FiniteDimensional ℝ V] in
theorem Realises.mem (ha : Realises H a A) : a ∈ fullGroup H.horizontal := by
  obtain ⟨U,h,_⟩ := ha
  exact ⟨U,h⟩

theorem GradedDerivation.in_component (h : GradedDerivation e i A) (t : ℝ)
    (hm : ContainsComponent H M) : h.block H t ∈ M := by
  apply hm _ (h.realises H t).mem
  let f := fun s => operator (h.block H s)
  have hc : Continuous f := restriction_cont H A
  have z : ContinuousLinearMap.id ℝ V ∈ Set.range f := by
    refine ⟨0,?_⟩
    change (restriction H A 0).toContinuousLinearMap = _
    rw [restriction_zero]
    rfl
  have sub : Set.range f ⊆ operators (fullGroup H.horizontal) := by
    rintro _ ⟨s,rfl⟩
    exact ⟨_,(h.realises H s).mem,rfl⟩
  exact (isPreconnected_range hc).subset_connectedComponentIn z sub (mem_range_self t)

def InBounds (m : ℝ) (a : V ≃ₗ[ℝ] V) : Prop :=
  ‖operator a‖ ≤ m ∧ ‖operator a.symm‖ ≤ m

theorem GradedDerivation.near_identity (h : GradedDerivation e i A) (hm : 1 < m) :
    ∀ᶠ t in 𝓝 (0 : ℝ), InBounds m (h.block H t) ∧ 0 < (flow A t).det := by
  have h0 : ‖(restriction H A 0).toContinuousLinearMap‖ < m := by
    rw [restriction_zero]
    exact lt_of_le_of_lt ContinuousLinearMap.norm_id_le hm
  have a : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(restriction H A t).toContinuousLinearMap‖ < m :=
    ((restriction_cont H A).norm.tendsto 0).eventually (gt_mem_nhds h0)
  have b : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa using
    (continuous_neg.tendsto (0 : ℝ))
  have det : 0 < (flow A 0).det := by
    rw [flow_zero]
    change 0 < LinearMap.det (LinearMap.id : L →ₗ[ℝ] L)
    simp
  have pos := ((ContinuousLinearMap.continuous_det.comp (flow_cont A)).tendsto 0).eventually
    (lt_mem_nhds det)
  filter_upwards [a,b.eventually a,pos] with t x y z
  exact ⟨⟨x.le,y.le⟩,z⟩

end QINilpotent.PaperII.Variation
