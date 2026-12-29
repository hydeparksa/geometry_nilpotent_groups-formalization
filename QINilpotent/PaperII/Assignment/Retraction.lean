module

public import QINilpotent.PaperII.Assignment.LeafTest

/-! Paper II §5, red:retract. A single target summand with a graded
coordinate retraction has a constant inverse assignment. The normalised
minimal example therefore admits no such non-zero proper summand. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

open Forms Variation Stratified Retract Homology
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {b' : V ≃ₗ[ℝ] V} {U : L →L[ℝ] L} {E F W : Submodule ℝ V}
    {R : L →L[ℝ] leafSpace e i E} {s : Set (Submodule ℝ V)}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {S : G → Prop} {B : G ≃ G} {K J : ℝ≥0}

theorem red_retract (μ : Measure G) [IsHaarMeasure μ]
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (fin : s.Finite) (perm : ∀ a ∈ fullGroup H.horizontal, E.map a.toLinearMap ∈ s)
    (dim : 2 ≤ finrank ℝ E) (coord : Coordinate H s E R) :
    ∃ F ∈ s, constantAssignment H.horizontal μ B F E := by
  let t := {F | ∃ d ∈ fullGroup H.horizontal, E.map d.toLinearMap = F}
  have sub : t ⊆ s := by
    rintro _ ⟨d,hd,rfl⟩
    exact perm d hd
  have cover : ∀ a ∈ fullGroup H.horizontal, ∃ F ∈ t, F.map a.toLinearMap = E := by
    intro a ha
    refine ⟨E.map a.symm.toLinearMap,⟨a.symm,(fullGroup H.horizontal).inv_mem ha,rfl⟩,?_⟩
    exact map_back (a := a.symm) rfl
  suffices ∃ F ∈ t, constantAssignment H.horizontal μ B F E by
    obtain ⟨F,hF,h⟩ := this
    exact ⟨F,sub hF,h⟩
  apply recognise_of_tests H hf hi (fin.subset sub) cover
  rintro F ⟨d,hd,he⟩ v hv _
  refine coord.test dim hd he ?_ hv
  intro a ha
  rw [← he,← Submodule.map_comp]
  exact perm (a*d) ((fullGroup H.horizontal).mul_mem ha hd)

theorem Coordinate.trivial (coord : Coordinate H s E R)
    (fin : s.Finite) (perm : ∀ a ∈ fullGroup H.horizontal, E.map a.toLinearMap ∈ s)
    (dim : 2 ≤ finrank ℝ E)
    (norm : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B) :
    E = ⊤ := by
  obtain ⟨_,hf,hi⟩ := norm.bilip
  obtain ⟨F,_,h⟩ := red_retract μ hf hi fin perm dim coord
  exact (h.trivial H norm irr).resolve_left (by rintro rfl; simp at dim)

end QINilpotent.PaperII.Assignment
