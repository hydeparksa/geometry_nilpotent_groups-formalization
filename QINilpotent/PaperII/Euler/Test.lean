module

public import QINilpotent.PaperII.Euler.Components

/-! The Euler test yields a homogeneous class of positive degree.
In fact one can choose its representative to be invariant under every element. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {n j : ℕ}
    {C : Type*} [Group C] [TopologicalSpace C] {A : LinearAction C L}
    [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ V]

def FixedCycle (H : Stratified e D i c) (A : LinearAction C L) : Prop :=
  ∃ (n j : ℕ) (x : Chain L (n+1)), x ∈ cycles e D n j ∧
    x ∉ boundaries H n j ∧ x ∈ (A.chains (n+1)).fixed

omit [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C] in
theorem Graded.homogeneous (h : Graded e D A) (H : Stratified e D i c)
    {x : Chain L (n+1)} (hx : x ∈ (A.chains (n+1)).fixed)
    (hz : Cycle e x) (hb : x ∉ LinearMap.range (boundaryMap H (n+1))) :
    FixedCycle H A := by
  by_contra bad
  apply hb
  rw [← pieces H x]
  refine Submodule.sum_mem _ fun j _ => ?_
  have b : piece H j x ∈ boundaries H n j := by
    by_contra hn
    exact bad ⟨n,j,_,piece_cycle H j hz,hn,h.piece_fixed H j hx⟩
  obtain ⟨y,_,hy⟩ := boundaries_iff.mp b
  exact ⟨y,hy⟩

theorem red_euler (H : Stratified e D i c) (h : Graded e D A)
    (u : A.eulerIntegral μ ≠ 1) : FixedCycle H A := by
  obtain ⟨_,_,_,hx,hz,hb⟩ := h.fixed_cycle μ H u
  exact h.homogeneous H hx hz hb

include μ in
theorem fixed_vector_test (H : Stratified e D i c) (h : Graded e D A)
    (u : ∀ k, ∃ v : L, v ≠ 0 ∧ A.act k v = v) : FixedCycle H A :=
  red_euler μ H h ((A.vanishes μ u).symm ▸ zero_ne_one)

end QINilpotent.PaperII.Euler
