module

public import QINilpotent.PaperII.LastCut.Height

/-! The word quotient endows the Carnot algebra with a model in which the horizontal action respects adjoints. -/
@[expose] public section
namespace QINilpotent.PaperII.LastLowering
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass LastCut
open scoped Submodule

universe uv

variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {b : Volume H μ α 2}
    {U R₀ : V →L[ℝ] V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {z z' : W}

structure Model (H : Stratified e D i c) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] where
  ρ : Rep (fullGroup H.horizontal) W
  map : W ≃ₗ[ℝ] L
  intertwine : ∀ ⦃X⦄, X ∈ operators (fullGroup H.horizontal) →
    ∀ z, extend H X (map z) = map (ρ.act X z)

omit [FiniteDimensional ℝ L] in
theorem word_orthogonal (H : Stratified e D i c) (a : Words e i c σ q) :
    Function.Bijective (q.domRestrict (LinearMap.ker q)ᗮ) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    exact Subtype.ext (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp x.property x.val h))
  · intro y
    obtain ⟨z,rfl⟩ := a.surjective H y
    have hz : z ∈ LinearMap.ker q ⊔ (LinearMap.ker q)ᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
      exact trivial
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨⟨v,hv⟩,?_⟩
    rw [map_add,LinearMap.mem_ker.mp hu,zero_add]
    rfl

theorem model_exists (p : PolarGroup (fullGroup H.horizontal)) :
    ∃ (W : Type uv) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W), Nonempty (Model H W) := by
  obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
  have act (X) (x : X ∈ operators (fullGroup H.horizontal)) (z) :
      extend H X (q z) = q (σ.act X z) := by
    have l := extend_lift H (subset_closure x)
    exact h.maps X _ l.first l.generator z
  have k : Invariant (ofAction (fullGroup H.horizontal) σ) (LinearMap.ker q) := by
    intro X m z hz
    change q (σ.act X z) = 0
    rw [← act X m,LinearMap.mem_ker.mp hz,map_zero]
  let a := k.orthogonal p
  let f := LinearEquiv.ofBijective _ (word_orthogonal H h)
  refine ⟨(LinearMap.ker q)ᗮ,inferInstance,inferInstance,inferInstance,⟨a.rep,f,?_⟩⟩
  intro X m z
  change extend H X (q z.val) = q (a.rep.act X z).val
  rw [a.act m]
  exact act X m z.val

end QINilpotent.PaperII.LastLowering
