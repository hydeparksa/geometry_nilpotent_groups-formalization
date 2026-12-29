module

public import QINilpotent.PaperII.Retract.Embedding

/-! A splitting reflects boundaries, both before and after the
homogeneous decomposition. Thus a non-zero class on a leaf survives. -/
@[expose] public section
namespace QINilpotent.PaperII.Retract
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}

omit [FiniteDimensional ℝ V]

noncomputable abbrev includeChain (e : ExpChart G L) (i : V →ₗ[ℝ] L)
    (E : Submodule ℝ V) (n : ℕ) := along (inclusion e i E) n

omit [FiniteDimensional ℝ L] in
theorem left_inverse {R : L →L[ℝ] leafSpace e i E}
    (k : ∀ x : leafSpace e i E, R x.val = x) (x : Chain (leafSpace e i E) n) :
    along R n (includeChain e i E n x) = x := by
  apply ContinuousLinearMap.ext
  intro α
  rw [along_apply,includeChain,along_apply]
  congr 1
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg α (funext fun l => k (v l))

theorem Split.reflects (s : Split H E) {x : Chain (leafSpace e i E) (n+1)}
    (b : includeChain e i E _ x ∈ LinearMap.range (boundaryMap H (n+1))) :
    x ∈ LinearMap.range (boundaryMap (H.leaf E) (n+1)) := by
  obtain ⟨R,r,k⟩ := s
  obtain ⟨y,hy⟩ := b
  refine ⟨along R _ y,?_⟩
  rw [r.boundary H (H.leaf E),hy,left_inverse k]

theorem Split.injective (s : Split H E) {x : Chain (leafSpace e i E) (n+1)}
    (b : includeChain e i E _ x ∈ boundaries H n j) :
    x ∈ boundaries (H.leaf E) n j := by
  obtain ⟨R,r,k⟩ := s
  have hb := r.boundaries_map (J:=H.leaf E) b
  rwa [left_inverse k] at hb

theorem include_cycle {x : Chain (leafSpace e i E) (n+1)}
    (a : x ∈ cycles (H.leafChart E) (H.leaf_invariant E).restrict n j) :
    includeChain e i E _ x ∈ cycles e D n j :=
  (included H E).cycle (H.leaf E) H a

end QINilpotent.PaperII.Retract
