module

public import QINilpotent.PaperII.Graph.Neighbourhood

/-! Paper II, Lemma red:graph. Recognise a neighbourhood
class from a single direction in one of its members. An edge rules
out the normalised irreducible case. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {v w u : V} {J : V →L[ℝ] V} {x : G} {ξ η : V →L[ℝ] ℝ}
    {B : G ≃ G} {k l : ℝ≥0} {A : V →ₗ[ℝ] V}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsHaarMeasure μ] [SecondCountableTopology G]
    {ι : Type*} [Finite ι] {R : ι → Submodule ℝ V} {j d a b : ι}
    {z : V}
open Variation MatrixGroup Orbit
variable {M : Subgroup (V ≃ₗ[ℝ] V)} {E F : Submodule ℝ V} {X : V →L[ℝ] V}
variable {adj : ι → ι → Prop}

theorem red_graph (p : Configuration H R adj) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) (a : ι) :
    ∃ b, constantAssignment H.horizontal μ B (classSum R adj (neighbours adj a))
      (classSum R adj (neighbours adj b)) := by
  let C := fun S : range (neighbours adj) => classSum R adj S.val
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p.simple a).ne
  have disj : Pairwise fun j d => Disjoint (C j) (C d) := fun _ _ h =>
    classes_disjoint p.decomp.ind (fun eq => h (Subtype.ext eq))
  have cov (g) (hg : g ∈ fullGroup H.horizontal) :
      ∃ j, (classSum R adj (neighbours adj a)).map g.toLinearMap = C j := by
    obtain ⟨σ,c⟩ := p.acts g hg
    exact ⟨⟨_,mem_range_self (σ a)⟩,c.class_image a⟩
  obtain ⟨⟨_,b,rfl⟩,h⟩ := line_recognition (μ := μ) H hf hi
    (member_le R adj a hv) nv disj cov (fun j => p.invariant hf hi hv (C j))
  exact ⟨b,h⟩

theorem no_edges (p : Configuration H R adj)
    (n : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B)
    (h : adj a b) : False := by
  obtain ⟨_,hf,hi⟩ := n.bilip
  obtain ⟨j,t⟩ := red_graph (μ := μ) p hf hi a
  obtain ⟨nz,pr⟩ := class_proper p.decomp.ind (fun j => (p.simple j).ne) h (p.loopless b)
  have f := t.trivial H n irr
  rw [← t.fixed H hf n.essential] at f
  exact f.elim nz pr

end QINilpotent.PaperII.Graph
