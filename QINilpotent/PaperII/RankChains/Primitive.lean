module

public import QINilpotent.PaperII.RankChains.Inverse

/-! A choice of primitives on the entire image of the CE boundary, natural for all graded automorphisms. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n}

omit [FiniteDimensional ℝ V] in
theorem natural (m : Realises H a A) (C : Chain L (n+1)) :
    boundaryMap H n (pushChain A _ C) = pushChain A _ (boundaryMap H n C) := by
  apply ContinuousLinearMap.ext
  intro b
  rw [Homology.push_apply,boundary_apply,boundary_apply,Homology.push_apply,ce_pull H (bracket m)]

structure Primitive (H : Stratified e D i c) (n : ℕ) where
  lift : Chain L n →ₗ[ℝ] Chain L (n+1)
  right : ∀ C ∈ LinearMap.range (boundaryMap H n), boundaryMap H n (lift C) = C
  equiv : ∀ X ∈ operators (fullGroup H.horizontal), ∀ C ∈ LinearMap.range (boundaryMap H n),
    lift (pushChain (extend H X) n C) = pushChain (extend H X) (n+1) (lift C)

theorem primitive (p : PolarGroup (fullGroup H.horizontal)) (n : ℕ) :
    Nonempty (Primitive H n) := by
  obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
  let ρ := ofAction (fullGroup H.horizontal) (σ.exterior (n+1))
  let f := (boundaryMap H n).comp (chain q (n+1))
  let a := fun X => pushChain (extend H X) n
  have b : ∀ X ∈ operators (fullGroup H.horizontal), ∀ z, f (ρ.act X z) = a X (f z) := by
    rintro _ ⟨u,hu,rfl⟩ z
    change boundaryMap H n (chain q _ ((σ.exterior _).act (operator u) z)) = _
    rw [Homology.equivariant h (extend_realises H hu)]
    exact natural (extend_realises H hu) _
  obtain ⟨g,r,k⟩ := partial_inverse (E := Chain L n) (W := ↥(⋀[ℝ]^(n+1) W)) p ρ f a b
  have s : LinearMap.range f = LinearMap.range (boundaryMap H n) := by
    unfold f
    rw [LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (chain_surjective (h.surjective H) (n+1)),Submodule.map_top]
  rw [s] at r k
  refine ⟨⟨(chain q (n+1)).comp g,r,?_⟩⟩
  rintro _ ⟨u,hu,rfl⟩ C m
  change chain q _ (g (a (operator u) C)) = _
  rw [k _ (mem_operators.mpr hu) C m]
  exact Homology.equivariant h (extend_realises H hu) (g C)

end QINilpotent.PaperII.RankOne
