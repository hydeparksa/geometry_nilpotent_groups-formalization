module

public import QINilpotent.PaperII.Compact.Scalar

/-! Reduction to the case of one-dimensional central weight spaces.
A normalised counterexample cannot itself be graded affine. -/
@[expose] public section
namespace QINilpotent.PaperII.CompactCase
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Centre
open scoped RealInnerProductSpace InnerProduct ContDiff

open Two Cartan Energy MeasureTheory Measure
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : MeasureTheory.Measure G}
    [MeasureTheory.Measure.IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] {B : G ≃ G}

structure Lines (H : Stratified e D i c) (T : Submodule ℝ (V →L[ℝ] V)) : Prop where
  centre : SymmetricCentre (fullGroup H.horizontal) T
  irr : Adapted.Irreducible (fullGroup H.horizontal)
  rank : ∀ α ∈ hWeights T, finrank ℝ (hSpace T α) = 1

omit [BorelSpace G] [Measure.IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem failure (n : Normalised H.horizontal μ B) : ¬ globalAffinity D := by
  intro g
  obtain ⟨_,hf,hi⟩ := n.bilip
  obtain ⟨a,ma,k⟩ := g B _ _ hf hi
  have eq (x) : B x = a x := by rw [k,n.one,one_mul]
  obtain ⟨A,t,_,l⟩ := n.attained
  have f (x) : A x = a x := by
    refine tendsto_nhds_unique (t x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [rescale,n.one,inv_one,one_mul,one_mul,eq,ma.graded r hr,MulEquiv.symm_apply_apply]
  obtain ⟨x,hx⟩ := n.moved
  refine hx ((eq x).trans (H.generates.unique (F := a) (map_one _) ?_ x))
  intro v x
  rw [map_mul,← f (H.horizontal.lift v),l,LinearMap.id_apply]

theorem lines (p : PolarGroup (fullGroup H.horizontal))
    (h : CompactDerived (fullGroup H.horizontal)) (f : H.tensor.first = ⊥)
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (n : Normalised H.horizontal μ B)
    (irr : irreducibleBlocks H.horizontal μ B) : ∃ T, Lines H T := by
  let T := centre (alg (fullGroup H.horizontal)) ⊓ symmetric V
  have z : SymmetricCentre (fullGroup H.horizontal) T := ⟨closed_full H,p,rfl⟩
  rcases z.scalar_or_lines n irr with one | ⟨_,r⟩
  · exact (failure n (scalar_affine z h one f nz μ)).elim
  obtain ⟨_,hf,hi⟩ := n.bilip
  exact ⟨T,z,irr.full H hf hi,r⟩

end QINilpotent.PaperII.CompactCase
