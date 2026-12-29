module

public import QINilpotent.PaperII.Higher.Differential
public import QINilpotent.PaperII.Higher.Degree

/-! The infinitesimal form of split:sign, with eigenvalue and raising equations modulo boundaries. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {b : ℕ} {C : Chain L n} {N : Submodule ℝ L}

open WallSpectrum

def ActsBy (H : Stratified e D i c) (N : Submodule ℝ L) (X : V →L[ℝ] V)
    (C : Chain L n) (r : ℝ) :=
  ∃ v, HasDerivAt (fun t => pushChain (extend H (flow X t)) n C) v 0 ∧
    v + (-r) • C ∈ boundsOn H N n

structure HighestCycle (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ)
    (J : Set (T →ₗ[ℝ] ℝ)) (j : ℕ) (ξ : T →ₗ[ℝ] ℝ) (C : Chain L n) : Prop where
  cycle : C ∈ cyclesOn H (faceAlgebra e i μ J) n
  live : C ∉ boundsOn H (faceAlgebra e i μ J) n
  homogeneous : WallSpectrum.Homogeneous H (faceAlgebra e i μ J) j C
  eigen : ∀ Z : T, ActsBy H (faceAlgebra e i μ J) Z.val C (((j:ℝ) • μ - ξ) Z)
  highest : ∀ β ∈ positive (fullGroup H.horizontal) Y, β ∈ AddSubmonoid.closure J →
    ∀ X ∈ rootSpace (fullGroup H.horizontal) T β, ActsBy H (faceAlgebra e i μ J) X C 0

namespace Frame
variable (f : Higher.Frame (fullGroup H.horizontal) Y μ x)
include f

theorem split_sign_deriv (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (l : EvenLoss J ξ) (p : Even j) (t : SeparatesNodes (fullGroup H.horizontal) Y J ξ)
    {C : Chain L (n+1)} (c₀ : HighestCycle H Y μ J j ξ C)
    (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    piece μ J = ⊤ ∧ ∀ α ∈ J, (j:ℝ) * μ (coroot α) - ξ (coroot α) = 0 := by
  obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
  let B : cyclesOn H (faceAlgebra e i μ J) (n+1) := ⟨C,c₀.cycle⟩
  obtain ⟨k,v⟩ := component_ne h B (f.survives a c₀.cycle.1 c₀.live)
  have w := degree_eq f.polar h c₀.homogeneous v
  subst k
  refine f.whole_of_zero a l.inside (positive_degree h v)
    (f.annihilates a l p t h v (mem_weight_rep.mpr ?_) ?_ bad)
  · intro Z
    obtain ⟨u,d,b⟩ := c₀.eigen Z
    exact component_differential f.polar h j B (f.torus.le Z.property) d b
  intro β m k X r
  obtain ⟨u,d,b⟩ := c₀.highest β m k X r
  exact (component_differential f.polar h j B r.1 d b).trans (zero_smul _ _)

end Frame

end QINilpotent.PaperII.Higher
