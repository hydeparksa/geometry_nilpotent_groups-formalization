module

public import QINilpotent.PaperII.AuditAssignment.Permutation

/-! Simultaneous permutations in red:retract and red:graph, including coincident open neighbourhoods. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module Set Filter MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open Assignment Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {B : G ≃ G} {k l : ℝ≥0}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsHaarMeasure μ] [SecondCountableTopology G]
    {ι : Type*} [Finite ι] {R : ι → Submodule ℝ V}


theorem retract_permutation (hf : LipschitzWith k B) (s : Set (Submodule ℝ V)) (fin : s.Finite)
    (hi : LipschitzWith l B.symm)
    (perm : ∀ E ∈ s, ∀ a ∈ fullGroup H.horizontal, E.map a.toLinearMap ∈ s)
    (dim : ∀ E ∈ s, 2 ≤ finrank ℝ E)
    (coord : ∀ E ∈ s, ∃ U, Coordinate H s E U) :
    Permuted H.horizontal μ B (fun E : s => E.val) := by
  let _ := fin.fintype
  apply inverse_permuted hf Subtype.val_injective
  rintro ⟨E,h⟩
  obtain ⟨_,u⟩ := coord E h
  obtain ⟨F,j,t⟩ := red_retract μ hf hi fin (perm E h) (dim E h) u
  exact ⟨⟨F,j⟩,t⟩

open Graph

theorem graph_permutation {adj : ι → ι → Prop} (p : Configuration H R adj)
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm) :
    Permuted H.horizontal μ B (fun S : range (neighbours adj) => classSum R adj S.val) := by
  apply permuted hf hi
  · intro j d eq
    by_contra n
    have a := classes_disjoint (adj := adj) p.decomp.ind (fun z => n (Subtype.ext z))
    change classSum R adj j.val = classSum R adj d.val at eq
    rw [← eq,disjoint_self] at a
    obtain ⟨v,hv⟩ := j.property
    apply (p.simple v).ne
    exact bot_unique ((member_le R adj v).trans (hv.symm ▸ a.le))
  · rintro ⟨_,j,rfl⟩
    obtain ⟨b,t⟩ := red_graph (μ := μ) p hf hi j
    exact ⟨⟨_,mem_range_self b⟩,t⟩

end QINilpotent.PaperII.Audit
