module

public import QINilpotent.PaperII.FourStrings.Bivector

/-! The two internal transvections fix the alternating tensor. Every other simple raising fixes its four entries separately. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Higher
open Higher.ShortString SymbolTest

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}
variable {P Q : V →L[ℝ] V} {γ ξ η : T →ₗ[ℝ] ℝ} {J : Set (T →ₗ[ℝ] ℝ)}

namespace Four
variable (d : Four (fullGroup H.horizontal) Y μ x α β P Q)

theorem first_transvection (t : ℝ) :
    pushChain (extend H (flow (P†) t)) 2 d.tensor = d.tensor := by
  have a := adj_alg d.frame.closed d.frame.polar d.one.1.1
  rw [tensor,map_sub (pushChain _ _),pair_push,pair_push,flow_at H a d.up₀,
    flow_pair H a d.up₃ d.up₂,flow_pair H a d.up₁ d.up₀,flow_at H a d.up₂,
    map_add SymbolLoss.pair,LinearMap.add_apply,map_smul SymbolLoss.pair,
    LinearMap.smul_apply,map_add,map_smul]
  abel

theorem second_transvection (t : ℝ) :
    pushChain (extend H (flow (Q†) t)) 2 d.tensor = d.tensor := by
  have a := adj_alg d.frame.closed d.frame.polar d.two.1.1
  rw [tensor,map_sub (pushChain _ _),pair_push,pair_push,flow_at H a d.lift₀,
    flow_at H a d.lift₃,flow_at H a d.lift₁,flow_pair H a d.lift₂ d.lift₁,
    map_add,map_smul,pair_zero,smul_zero,add_zero]

theorem fixed : SimpleFixed H Y d.tensor := by
  intro γ k A m
  have v := d.frame.torus.adj_root d.frame.closed d.frame.polar m
  by_cases a : γ = α
  · subst γ
    obtain ⟨t,h⟩ := line_smul d.one.1 d.one.ne (d.frame.lines k) v
    have e : t • (P†) = A := by rw [← adj_smul,h,ContinuousLinearMap.adjoint_adjoint]
    rw [← e]
    exact d.first_transvection t
  by_cases b : γ = β
  · subst γ
    obtain ⟨t,h⟩ := line_smul d.two.1 d.two.ne (d.frame.lines k) v
    have e : t • (Q†) = A := by rw [← adj_smul,h,ContinuousLinearMap.adjoint_adjoint]
    rw [← e]
    exact d.second_transvection t
  obtain ⟨h₀,h₁,h₂,h₃⟩ := d.away k a b m
  rw [show NormedSpace.exp A = flow A 1 by rw [flow,one_smul],tensor,map_sub (pushChain _ _),
    pair_push,pair_push,flow_at H m.1 h₀,flow_at H m.1 h₁,flow_at H m.1 h₂,flow_at H m.1 h₃]

end Four

end QINilpotent.PaperII.Images
