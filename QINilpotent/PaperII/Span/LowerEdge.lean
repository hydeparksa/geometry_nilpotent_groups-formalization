module

public import QINilpotent.PaperII.Span.Incidence

/-! Different active sets give an edge. A lowering operator
which kills one vector preserves its centraliser. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure

theorem lower_commutes (m : X ∈ alg (fullGroup H.horizontal))
    (p : e.ad (i x) (i y) = 0) (k : X y = 0) : e.ad (i (X x)) (i y) = 0 := by
  let W : Submodule ℝ (V →L[ℝ] V) :=
    LinearMap.ker (((ContinuousLinearMap.apply ℝ L (i y)).comp e.ad).toLinearMap.comp
      (i.comp (ContinuousLinearMap.apply ℝ V x).toLinearMap))
  change X ∈ W
  refine deriv_mem (flow_deriv_zero X) (.of_forall fun t => ?_)
  have h := Graph.commute_image ((closed_full H).line m t) p
  rwa [flow_eigen (show X y = (0 : ℝ) • y by rw [k,zero_smul]),mul_zero,Real.exp_zero,one_smul] at h

theorem Family.edge (f : Family (fullGroup H.horizontal) Y μ S) (a : α ∈ S) (b : β ∈ S)
    (d : active (fullGroup H.horizontal) Y α ≠ active (fullGroup H.horizontal) Y β)
    (hx : x ∈ hSpace T α) (nx : x ≠ 0) (hy : y ∈ hSpace T β) (ny : y ≠ 0)
    (g : e.ad (i x) (i y) = 0) :
    Graph.Edge e i (cyclic (fullGroup H.horizontal) (hSpace T α))
      (cyclic (fullGroup H.horizontal) (hSpace T β)) := by
  obtain ⟨γ,t,v⟩ := f.difference a b d
  obtain ⟨X,h,n⟩ := mem_adjointWeights.mp t.1.2
  have k := f.kill (f.highest b) t.1 v h hy
  have u := le_cyclic (fullGroup H.horizontal) (hSpace T α) hx
  exact ⟨X x,algebra_preserves f.closed _ h.1 _ u,x,u,f.independent (f.highest a) t h n hx nx,
    y,le_cyclic _ _ hy,ny,lower_commutes (H := H) h.1 g k,g⟩

end QINilpotent.PaperII.Span
