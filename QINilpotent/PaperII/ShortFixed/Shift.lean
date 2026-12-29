module

public import QINilpotent.PaperII.ShortCells.Sector

/-! A fixed line and its dual shift the double grading by opposite amounts. Insertion and deletion leave the exterior slots untouched. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open RankOne.Data (label)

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
    {m l : ℕ} {ξ : L →L[ℝ] ℝ}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

namespace Parameters
variable (d : Parameters (fullGroup H.horizontal) Y α U)
include d in

theorem pairing (h : Line H Y α j t u) : ∃ ξ, Pairing H Y α j t u ξ := by
  obtain ⟨ξ,f,b⟩ := dual d.polar h.live
  refine ⟨ξ,h,f,?_,?_,?_⟩
  · intro a ha
    rw [← extend_dilation H ha]
    apply b _ (scalar_blocks H _ ha)
    rw [adj_smul,ContinuousLinearMap.adjoint_one,extend_dilation H ha,h.degree a ha]
  · apply b _ d.axis_mem
    rw [adj_flow,d.torus.sym (coroot α).property]
    exact h.eigen
  intro X m
  have g := b X (mem_K.mp (mem_Mstar.mp m).1.orthogonal).1 1
    (by rw [h.fixed _ (adj_Mstar m),one_smul])
  rwa [one_smul] at g


theorem insert (a : Line H Y α l θ u) (h : f ∈ d.cells j t n k) :
    (insertAt n u).compAlternatingMap f ∈ d.cells (l+j) (θ+t) (n+1) k := by
  constructor
  · intro y r hy
    constructor
    · intro b hb
      rw [LinearMap.compAlternatingMap_apply,push_insert,a.degree b hb,(h.1 y r hy).1 b hb,
        insert_scale,map_smul,pow_add,mul_smul]
    apply eigen.mpr
    rw [LinearMap.compAlternatingMap_apply,push_insert,a.eigen,eigen.mp (h.1 y r hy).2,
      insert_scale,map_smul,add_assoc,Real.exp_add θ,mul_smul]
  intro X hx r
  change pushChain _ _ (insertAt n u (f r)) = _
  rw [push_insert,a.fixed _ hx,h.2 _ hx r]
  rfl

theorem remove (a : Pairing H Y α l θ u ξ) (h : g ∈ d.cells (l+j) (θ+t) (n+1) k) :
    (delete n ξ).compAlternatingMap g ∈ d.cells j t n k := by
  constructor
  · intro y r hy
    constructor
    · intro b hb
      apply deleted (g r) (a.scales _ hb) (pow_ne_zero _ hb.ne')
      rw [(h.1 y r hy).1 b hb,pow_add]
    apply eigen.mpr
    apply deleted (g r) a.acts (Real.exp_ne_zero _)
    rw [eigen.mp (h.1 y r hy).2,add_assoc,Real.exp_add]
  intro X hx r
  have e := natural_delete ξ (g r) (A := extend H X) (t := 1) (by rw [a.fixes _ hx,one_smul])
  rw [h.2 _ hx r,one_smul] at e
  exact e.symm


end Parameters

end QINilpotent.PaperII.Short
