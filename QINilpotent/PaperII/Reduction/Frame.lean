module

public import QINilpotent.PaperII.Reduction.Conclusion
public import QINilpotent.PaperII.Adapted.Frame

/-! Normalisation and irreducibility survive the change to an
adapted Euclidean frame. In particular the identity remains in
the essential range of the first blocks. -/
@[expose] public section
namespace QINilpotent.PaperII.Reduction
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Separation
open scoped RealInnerProductSpace InnerProduct

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L]
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (b : U ≃ₗ[ℝ] V)
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    {B : G ≃ G} {g : G} {a : V →ₗ[ℝ] V}

noncomputable def change (a : V →ₗ[ℝ] V) :=
  b.symm.toLinearMap.comp (a.comp b.toLinearMap)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
theorem change_block (t : blockAt H.horizontal B g a) :
    blockAt (reframe H b).horizontal B g (change b a) := by
  obtain ⟨A,h,u,z⟩ := t
  refine ⟨A,h,u,?_⟩
  intro v
  change A (H.horizontal.lift (b v)) = H.horizontal.lift (b (b.symm (a (b v))))
  rw [b.apply_symm_apply,z]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
theorem change_id : change b LinearMap.id = LinearMap.id := by
  ext
  simp [change]

variable [MeasurableSpace G] {vol : Measure G}

theorem frame_normal (n : Normalised H.horizontal vol B) :
    Normalised (reframe H b).horizontal vol B := by
  refine ⟨n.bilip,n.one,by rw [← change_id b]; exact change_block H b n.attained,?_,n.moved⟩
  let f (A : V →L[ℝ] V) := b.symm.toLinearMap.toContinuousLinearMap.comp
    (A.comp b.toLinearMap.toContinuousLinearMap)
  have t : Continuous f := continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  intro S hs
  rw [← change_id b] at hs
  have p := n.essential (f ⁻¹' S) ((t.tendsto _) hs)
  apply p.mono
  rintro x ⟨a,m,q⟩
  exact ⟨_,change_block H b m,q⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
theorem frame_blocks (irr : irreducibleBlocks H.horizontal vol B) :
    irreducibleBlocks (reframe H b).horizontal vol B := by
  intro E p
  have q : ∀ᵐ g ∂vol, ∀ a, blockAt H.horizontal B g a →
      (E.map b.toLinearMap).map a = E.map b.toLinearMap := by
    filter_upwards [p] with g h a t
    have d : a.comp b.toLinearMap = b.toLinearMap.comp (change b a) := by
      ext
      simp [change]
    rw [← Submodule.map_comp,d,Submodule.map_comp,h _ (change_block H b t)]
  have j := Submodule.map_injective_of_injective (f := b.toLinearMap) b.injective
  rcases irr _ q with h|h
  · exact Or.inl (j (by rw [h,Submodule.map_bot]))
  · exact Or.inr (j (by rw [h,Submodule.map_top,b.range]))

end QINilpotent.PaperII.Reduction
