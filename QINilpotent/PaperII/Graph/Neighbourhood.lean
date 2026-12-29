module

public import QINilpotent.PaperII.Graph.Classes

/-! At almost every pair of points on a line in a summand
the two permutations agree on all neighbours. Thus they also give
the same image to the class sum of that summand. -/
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

structure Configuration (H : Stratified e D i c) (R : ι → Submodule ℝ V)
    (adj : ι → ι → Prop) : Prop where
  decomp : Decomposition H.horizontal R
  simple : ∀ a, Simple (fullGroup H.horizontal) (R a)
  loopless : ∀ a, ¬ adj a a
  symm : ∀ ⦃a b⦄, adj a b → adj b a
  acts : ∀ g ∈ fullGroup H.horizontal, ∃ σ, Acts R adj g.toLinearMap σ
  edge : ∀ ⦃a b⦄, adj a b → Edge e i (R a) (R b)

omit [Finite ι] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem Configuration.block_acts (p : Configuration H R adj)
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (h : blockAt H.horizontal B x A) : ∃ σ, Acts R adj A σ :=
  p.acts (LinearEquiv.ofBijective A (H.block_equiv hf hi h).1) (blockAt.mem_fullGroup h hf hi)

theorem Configuration.invariant (p : Configuration H R adj)
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm) (hz : z ∈ R a)
    (F : Submodule ℝ V) :
    Invariant H.horizontal μ z (imageEvent H.horizontal B (classSum R adj (neighbours adj a)) F) := by
  have inv (b d : ι) :
      ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, adj a b → imageEvent H.horizontal B (R b) (R d) x →
        imageEvent H.horizontal B (R b) (R d) (path H.horizontal x z t) := by
    by_cases h : adj a b
    · have ne : b ≠ a := fun e => p.loopless a (e ▸ h)
      have v := edge_event (μ := μ) p.decomp hf hi p.simple (p.edge (p.symm h)) ne hz d
      filter_upwards [v] with x hx
      filter_upwards [hx] with t ht using fun _ => ht
    filter_upwards with x
    filter_upwards with t using fun u => (h u).elim
  have ml : Measurable (fun t : ℝ => H.horizontal.lift (t • z)) := by
    obtain ⟨_,l⟩ := path_lip H.horizontal 1 z
    rw [show (fun t : ℝ => H.horizontal.lift (t • z)) = path H.horizontal 1 z by
      funext t; simp [path]]
    exact l.continuous.measurable
  filter_upwards [parallel_ae ml (H.ae_block μ hf),
    ae_all_iff.mpr (fun b => ae_all_iff.mpr (inv b))] with x hx g
  filter_upwards [hx,ae_all_iff.mpr (fun b => ae_all_iff.mpr (g b))] with t ht f
  rintro ⟨A,m,s⟩
  obtain ⟨C,u⟩ := ht
  obtain ⟨σ,c⟩ := p.block_acts hf hi m
  obtain ⟨τ,k⟩ := p.block_acts hf hi u
  refine ⟨C,u,(c.class_eq k p.decomp.ind (fun j => (p.simple j).ne) ?_).trans s⟩
  intro b h
  obtain ⟨U,q,l⟩ := f b (σ b) h ⟨A,m,c.sends b⟩
  rw [c.sends,u.unique q,l]

end QINilpotent.PaperII.Graph
