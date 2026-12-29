module

public import QINilpotent.PaperII.Retract.Injection

/-! Take a homogeneous component only after passing to fixed
classes. A cycle fixed modulo boundaries need not itself be fixed. -/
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

theorem homogeneous_part (H : Stratified e D i c) {x : Chain L (n+1)}
    (hb : x ∉ LinearMap.range (boundaryMap H (n+1))) :
    ∃ j, Euler.piece H j x ∉ boundaries H n j := by
  by_contra! h
  apply hb
  rw [← pieces H x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨y,_,hy⟩ := boundaries_iff.mp (h j)
  exact ⟨y,hy⟩

theorem piece_boundary (H : Stratified e D i c) (j : ℕ) {x : Chain L (n+1)}
    (b : x ∈ LinearMap.range (boundaryMap H (n+1))) :
    Euler.piece H j x ∈ boundaries H n j := by
  obtain ⟨y,rfl⟩ := b
  refine boundaries_iff.mpr ⟨_,piece_weight H j y,?_⟩
  apply ContinuousLinearMap.ext
  intro α
  change y (project H _ j (ce e α)) = y (ce e (project H _ j α))
  rw [project_ce]

theorem piece_invariant (H : Stratified e D i c) (j : ℕ) {x : Chain L (n+1)}
    (h : GradedMap e D e D A)
    (b : pushChain A _ x - x ∈ LinearMap.range (boundaryMap H (n+1))) :
    pushChain A _ (Euler.piece H j x) - Euler.piece H j x ∈ boundaries H n j := by
  have eq : pushChain A _ (Euler.piece H j x) - Euler.piece H j x =
      Euler.piece H j (pushChain A _ x - x) := by
    apply ContinuousLinearMap.ext
    intro α
    let f : Form L (n+1) →ₗ[ℝ] Form L (n+1) :=
      (ContinuousAlternatingMap.compContinuousLinearMapCLM A).toLinearMap
    have w : ∀ ⦃l β⦄, formWeight e D l β → formWeight e D l (f β) :=
      fun _ _ hb r hr => hb.scale hr (h.scale hr)
    change x (project H _ j (f α)) - x (project H _ j α) =
      x (f (project H _ j α)) - x (project H _ j α)
    rw [project_natural H f w]
  rw [eq]
  exact piece_boundary H j b

end QINilpotent.PaperII.Retract
