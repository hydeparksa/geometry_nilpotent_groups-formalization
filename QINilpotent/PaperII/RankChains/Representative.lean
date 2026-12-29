module

public import QINilpotent.PaperII.RankChains.Cartan

/-! Natural representatives and the quotient map on cycles of a given Carnot degree. -/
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

structure Bridge (H : Stratified e D i c) (ρ : Rep (fullGroup H.horizontal) W) (n j : ℕ) where
  repr : W →ₗ[ℝ] Chain L (n+1)
  proj : Chain L (n+1) →ₗ[ℝ] W
  cycle : ∀ z, repr z ∈ cycles e D n j
  section_eq : ∀ z, proj (repr z) = z
  exact : ∀ C ∈ cycles e D n j, proj C = 0 ↔ C ∈ LinearMap.range (boundaryMap H (n+1))
  act : ∀ X ∈ operators (fullGroup H.horizontal), ∀ z,
    repr (ρ.act X z) = pushChain (extend H X) _ (repr z)
  natural : ∀ X ∈ operators (fullGroup H.horizontal), ∀ C ∈ cycles e D n j,
    proj (pushChain (extend H X) _ C) = ρ.act X (proj C)

theorem bridge (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (n j : ℕ) : Nonempty (Bridge H (representation p h n j) n j) := by
  let S := cycles e D n j
  obtain ⟨g,b⟩ := LinearMap.exists_leftInverse_of_injective (K := ℝ)
    (V := ↥S) (V' := Chain L (n+1)) S.subtype
    (Submodule.ker_subtype S)
  let π := (classOf H (h.surjective H) n j).comp g
  have eq (C : Chain L (n+1)) (hC : C ∈ S) : π C =
      classOf H (h.surjective H) n j ⟨C,hC⟩ :=
    congrArg (classOf H (h.surjective H) n j) (LinearMap.congr_fun b ⟨C,hC⟩)
  let l := (chain q (n+1)).comp (classes H q n j).subtype
  have hc (z : classes H q n j) : l z ∈ S := z.property.1
  refine ⟨⟨l,π,hc,?_,?_,?_,?_⟩⟩
  · intro z
    rw [eq _ (hc z)]
    apply evaluate_injective H q n j
    rw [class_eval]
    rfl
  · intro C hC
    rw [eq C hC,class_zero]
    constructor
    · intro a
      obtain ⟨y,_,b⟩ := boundaries_iff.mp a
      exact ⟨y,b⟩
    rintro ⟨y,rfl⟩
    refine ⟨hC,LinearMap.mem_ker.mpr (LinearMap.ext fun zeta => ?_)⟩
    change boundaryMap H (n+1) y zeta.val = 0
    rw [boundary_apply,show ce e zeta.val = 0 from zeta.property.1,map_zero]
  · rintro _ ⟨a,m,rfl⟩ z
    exact class_action p h (extend_realises H m) z
  rintro _ ⟨a,m,rfl⟩ C hC
  have r := extend_realises H m
  rw [eq C hC,eq _ (push_cycle r hC)]
  exact class_equivariant p h r ⟨C,hC⟩

end QINilpotent.PaperII.RankOne
