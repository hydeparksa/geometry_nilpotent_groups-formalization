module

public import QINilpotent.PaperII.SymbolComplexCap.Pure

/-! Vanishing of the higher relation spaces lets every ideal one-chain of the relevant weight lift through contraction. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H n} {l : Dual ℂ (Vec M)}
variable {C₀ : Vec (Chain L 0)} {C₁ : Vec (Chain L 1)} {B₂ : Vec (Chain L 2)}
    {C₃ : Vec (Chain L 3)}

theorem cap_lift_steps (h : K.Highest μ ρ) (t : K.NoHigher μ 1 q δ)
    (a : δ-κ ∈ K.cone) (p : PureC K μ j κ C₁)
    (z : con 0 (cov H ρ) C₁ = 0) (r : q ≤ j+1) (m : ℕ) (u : c+1 < j+m) :
    ∃ B, PureC K μ (j+1) κ B ∧ bd H 1 B = 0 ∧ con 1 (cov H ρ) B = C₁ := by
  induction m generalizing j C₁ with
  | zero =>
    have e : C₁ = 0 := by
      by_contra v
      have := degree_limit H p.deg v
      omega
    exact ⟨0,pure_zeroC _ _ _ _ _,map_zero _,(map_zero _).trans e.symm⟩
  | succ m ih =>
    obtain ⟨x,l,d⟩ := h.unit
    have e₀ := (cov_inc H ρ x).trans d
    have y := p.insert l d
    have v := con_bd_ins H e₀ z (bd_one H C₁)
    obtain ⟨B,b,r,k⟩ := ih y.boundary v (by omega) (by omega)
    have m : B ∈ (boundaries H 1 (j+1+1)).baseChange ℂ :=
      of_not_not fun n => t (by omega) a ⟨_,b,r,n⟩
    obtain ⟨E,f,e⟩ := boundaryC_lift b m
    refine ⟨_,y.add (f.cap h),?_,?_⟩
    · have eq := con_bd H ρ E
      rwa [map_add,← k,← e]
    rw [map_add,con_square,add_zero,con_ins_unit e₀ z]

theorem cap_lift (h : K.Highest μ ρ) (t : K.NoHigher μ 1 q δ)
    (a : δ-κ ∈ K.cone) (p : PureC K μ j κ C₁)
    (z : con 0 (cov H ρ) C₁ = 0) (r : q ≤ j+1) :
    ∃ B, PureC K μ (j+1) κ B ∧ bd H 1 B = 0 ∧ con 1 (cov H ρ) B = C₁ :=
  cap_lift_steps h t a p z r (c+2) (by omega)

end SymbolComplex

end QINilpotent.PaperII
