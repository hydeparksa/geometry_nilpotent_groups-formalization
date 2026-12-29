module

public import QINilpotent.PaperII.Higher.FaceClass

/-! Paper II §15, split:sign. A surviving even highest class forces the full face and zero internal labels. -/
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

namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x)
include f

open WallSpectrum

theorem internal_class (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    {C : Chain L (n+1)} (c₀ : FaceClass H Y μ J j ξ C) (h : Words e i c σ q) :
    ∃ z : classes H q n j, z ≠ 0 ∧
      z ∈ weight ((representation f.polar h n j).axis T) ((j:ℝ) • μ - ξ) ∧
      InternalHighest (representation f.polar h n j) Y J z := by
  let B : cyclesOn H (faceAlgebra e i μ J) (n+1) := ⟨C,c₀.cycle⟩
  obtain ⟨k,v⟩ := component_ne h B (f.survives a c₀.cycle.1 c₀.live)
  have t := degree_eq f.polar h c₀.homogeneous v
  subst k
  refine ⟨component h j B,v,mem_weight_rep.mpr ?_,?_⟩
  · intro Z
    apply flow_derivative f.closed f.torus (t := 1) one_ne_zero
    rw [one_mul]
    exact component_act f.polar h j B (f.closed.line (f.torus.le Z.property) _) (c₀.eigen Z)
  intro β v l X m
  apply Detection.kills_of_constant
  intro t
  simpa only [one_smul] using component_act f.polar h j B (f.closed.line m.1 t)
    (r := 1) (c₀.highest β v l X m t)

theorem split_sign (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (l : EvenLoss J ξ) (p : Even j) (t : SeparatesNodes (fullGroup H.horizontal) Y J ξ)
    {C : Chain L (n+1)} (c₀ : FaceClass H Y μ J j ξ C)
    (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    piece μ J = ⊤ ∧ ∀ α ∈ J, (j:ℝ) * μ (coroot α) - ξ (coroot α) = 0 := by
  obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
  obtain ⟨z,nz,m,g⟩ := f.internal_class a c₀ h
  exact f.whole_of_zero a l.inside (positive_degree h nz) (f.annihilates a l p t h nz m g bad)

end Frame

end QINilpotent.PaperII.Higher
