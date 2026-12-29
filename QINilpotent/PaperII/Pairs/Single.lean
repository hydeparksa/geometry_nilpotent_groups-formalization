module

public import QINilpotent.PaperII.Pairs.Independent

/-! For the independent pair choose a central direction
vanishing on exactly its two horizontal weights. Recognition a
second time proves that these two lines span the whole space. -/
@[expose] public section
namespace QINilpotent.PaperII.Pairs
open Module Filter Topology Set Metric Variation Adapted Homology Retract MatrixGroup Roots Orbit Centre CompactCase
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}
    {γ δ σ τ : T →ₗ[ℝ] ℝ} {Y Z : T} {x y u v w : V} {z : L}
    {S R : Set (T →ₗ[ℝ] ℝ)} {E : Submodule ℝ V} {M U : Submodule ℝ L}

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem Pair.choice (h : Pair e i α β x y) (m : Matching e i σ) (H : Stratified e D i c)
    (f : ∀ γ ∈ ({α,β} : Set _), γ Y = 0)
    (g : ∀ γ ∈ hWeights T, γ ∉ ({α,β} : Set _) → γ Y ≠ 0) :
    Choice e i σ Y {α,β} (others e i α β) := by
  refine ⟨⟨?_,?_⟩,?_,f,?_,?_⟩
  · rw [← m h.edge,LinearMap.add_apply,f α (by simp),f β (by simp),zero_add]
  · rintro _ ⟨_,_,p,rfl⟩ ne
    exact (ne (m p)).elim
  · have eq := m h.edge
    have d := h.edge.flip H
    rintro γ (rfl|rfl)
    · exact ⟨_,Or.inr rfl,h.edge,eq⟩
    · exact ⟨_,Or.inl rfl,d,(add_comm _ _).trans eq⟩
  · intro γ a z n
    exact (g γ a n z).elim
  · intro γ δ _ n u hu v hv
    by_cases z : e.ad (i u) (i v) = 0
    · rw [z]; exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨_,_,u,v,n,⟨hu,hv,z⟩,rfl⟩

open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {μ : MeasureTheory.Measure G}
    [MeasureTheory.Measure.IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] {B : G ≃ G}

theorem single (l : CompactCase.Lines H T) (nz : ∃ x y z, H.tensor.T x y z ≠ 0)
    (norm : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B) :
    ∃ (α β : T →ₗ[ℝ] ℝ) (x y : V), Pair e i α β x y ∧ faceSpace {α,β} = ⊤ := by
  obtain ⟨σ,p⟩ := peak l nz
  have m := matching l p norm irr
  obtain ⟨α,β,x,y,h,n⟩ := independent l m nz
  obtain ⟨Y,u,v,g⟩ := avoid l h.edge
  have f : ∀ γ ∈ ({α,β} : Set _), γ Y = 0 := by
    rintro _ (rfl|rfl) <;> assumption
  obtain ⟨A,t⟩ := acts l Y
  exact ⟨_,_,_,_,h,(h.choice m H f g).top l ⟨α,Or.inl rfl⟩ t (h.selection l m n t f) norm irr⟩

end QINilpotent.PaperII.Pairs
