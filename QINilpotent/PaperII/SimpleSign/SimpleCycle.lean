module

public import QINilpotent.PaperII.SimpleSign.Internal

/-! The sign test on a cycle with exact torus and simple raising equations. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering WallSpectrum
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

structure SimpleCycle (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ)
    (J : Set (T →ₗ[ℝ] ℝ)) (j : ℕ) (ξ : T →ₗ[ℝ] ℝ) (C : Chain L n) : Prop where
  cycle : C ∈ cyclesOn H (faceAlgebra e i μ J) n
  live : C ∉ boundsOn H (faceAlgebra e i μ J) n
  degree : ∀ r : ℝ, 0 < r → pushChain (D.linear e r) n C = (r^j) • C
  eigen : ∀ Z : T, pushChain (extend H (flow Z.val 1)) n C =
    Real.exp (((j:ℝ) • μ - ξ) Z) • C
  highest : ∀ α ∈ J, ∃ X, UnitLowering (fullGroup H.horizontal) α X ∧
    ∀ t : ℝ, pushChain (extend H (flow (X†) t)) n C = C

namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x)
include f

theorem simple_sign (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (l : EvenLoss J ξ) (p : Even j) (t : SeparatesNodes (fullGroup H.horizontal) Y J ξ)
    {C : Chain L (n+1)} (c₀ : SimpleCycle H Y μ J j ξ C)
    (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    piece μ J = ⊤ ∧ ∀ α ∈ J, (j:ℝ) * μ (coroot α) - ξ (coroot α) = 0 := by
  obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
  let B : cyclesOn H (faceAlgebra e i μ J) (n+1) := ⟨C,c₀.cycle⟩
  obtain ⟨k,v⟩ := component_ne h B (f.survives a c₀.cycle.1 c₀.live)
  have hc : WallSpectrum.Homogeneous H (faceAlgebra e i μ J) j C := by
    intro r pr
    rw [c₀.degree r pr,← add_smul,add_neg_cancel,zero_smul]
    exact Submodule.zero_mem _
  have g := degree_eq f.polar h hc v
  subst k
  have m : component h j B ∈ weight ((representation f.polar h n j).axis T) ((j:ℝ) • μ - ξ) := by
    refine mem_weight_rep.mpr ?_
    intro Z
    apply WallSpectrum.flow_derivative f.closed f.torus (t := 1) one_ne_zero
    rw [one_mul]
    apply component_act f.polar h j B (f.closed.line (f.torus.le Z.property) _)
    change pushChain _ _ C + _ • C ∈ _
    rw [c₀.eigen,← add_smul,add_neg_cancel,zero_smul]
    exact Submodule.zero_mem _
  refine f.whole_of_zero a l.inside (positive_degree h v)
    (f.annihilates a l p t h v m (f.of_simple a l.inside h m ?_) bad)
  intro α k
  obtain ⟨X,r,u⟩ := c₀.highest α k
  refine ⟨X,r,Detection.kills_of_constant ?_⟩
  intro b
  have w := adj_alg f.closed f.polar r.1.1
  have s := component_act f.polar h j B (f.closed.line w b) (r := 1)
  rw [one_smul] at s
  apply s
  change pushChain _ _ C + _ • C ∈ _
  rw [u,← one_smul ℝ C,smul_smul,mul_one,← add_smul,add_neg_cancel,zero_smul]
  exact Submodule.zero_mem _

end Frame

end QINilpotent.PaperII.Higher
