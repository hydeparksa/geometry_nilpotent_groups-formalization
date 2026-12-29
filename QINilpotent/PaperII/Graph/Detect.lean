module

public import QINilpotent.PaperII.Graph.Cone

/-! The non-zero sets of countably many defects recover the
assignment event of the first summand. -/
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
    {ι : Type*} [Finite ι] {R : ι → Submodule ℝ V} {j d a b : ι}

noncomputable def sample (H : Stratified e D i c) (B : G ≃ G) (J : V →L[ℝ] V)
    (v w : V) (n : ℕ) :=
  let p := probes V n
  defect H B J (cone p.1 p.2) p.2 v w

omit [Finite ι] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem detect (r : Decomposition H.horizontal R)
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm) (q : Projection R d J)
    (hv : v ∈ R a) (hw : w ∈ R a) (ind : LinearIndependent ℝ ![v,w])
    (m : blockAt H.horizontal B x A) :
    (∃ n, sample H B J v w n x ≠ 0) ↔ (R a).map A = R d := by
  let g := LinearEquiv.ofBijective A (H.block_equiv hf hi m).1
  have hg : g ∈ fullGroup H.horizontal := blockAt.mem_fullGroup m hf hi
  constructor
  · rintro ⟨n,t⟩
    by_contra z
    apply t
    have kill (u) (k : u ∈ R a) : J (A u) = 0 := q.off r hg k z
    simp only [sample,defect,reading_eq hf m,kill _ hv,kill _ hw,
      kill _ ((R a).add_mem hv hw),probe_zero,sub_zero]
  intro f
  have img (u) (k : u ∈ R a) : J (A u) = A u :=
    q.fix _ (f ▸ (show A u ∈ (R a).map A from ⟨u,k,rfl⟩))
  have p := ind.map' A (LinearMap.ker_eq_bot.mpr g.injective)
  rw [show A ∘ ![v,w] = ![A v,A w] by funext l; fin_cases l <;> rfl] at p
  obtain ⟨n,hn⟩ := cone_detect p
  refine ⟨n,?_⟩
  simp only [sample,defect,reading_eq hf m,img _ hv,img _ hw,map_add]
  exact hn

omit [Finite ι] in
theorem recover (r : Decomposition H.horizontal R)
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm) (q : Projection R d J)
    (hv : v ∈ R a) (hw : w ∈ R a) (ind : LinearIndependent ℝ ![v,w])
    (hu : u ∈ R a) (nu : u ≠ 0) :
    ∀ᵐ x ∂μ, indicator H B u (R d) x ≠ 0 ↔ ∃ n, sample H B J v w n x ≠ 0 := by
  filter_upwards [H.ae_block μ hf] with x hx
  obtain ⟨A,m⟩ := hx
  exact (indicator_eval r hf hi hu nu m d).trans (detect r hf hi q hv hw ind m).symm

end QINilpotent.PaperII.Graph
