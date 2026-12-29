module

public import QINilpotent.PaperII.SymbolPresentationChains.Triple

/-! The cocycle identity is precisely vanishing on three-boundaries. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}
variable {W₀ : Type*} [AddCommGroup W₀] [Module ℂ W₀]
    {b : Vec (Chain L 2) →ₗ[ℂ] W₀}

def Closed (e : ExpChart G L) (b : Vec (Chain L 2) →ₗ[ℂ] W₀) :=
  ∀ x y z, b (pair x (bracketC e y z)) =
    b (pair (bracketC e x y) z) + b (pair y (bracketC e x z))

omit [FiniteDimensional ℝ V]

theorem closed_of_bd (H : Stratified e D i c) (k : ∀ C, b (bd H 2 C) = 0) : Closed e b := by
  intro x y z
  rw [← triple H,map_add,map_add,k,zero_add]

theorem Closed.boundary (H : Stratified e D i c) (k : Closed e b) (C : Vec (Chain L 3)) :
    b (bd H 2 C) = 0 := by
  have t : (b.comp (bd H 2)).ker = ⊤ := by
    apply chains_top
    intro v
    have e₀ : v = ![v 0,v 1,v 2] := by ext j;fin_cases j <;> rfl
    let x := inc (v 0)
    let y := inc (v 1)
    let z := inc (v 2)
    have m : inc (simple v) = ins 2 x (pair y z) := by
      conv => lhs;rw [e₀]
      unfold x y z
      rw [pair,base₂_inc,base_inc,ins_inc,base_inc]
      rfl
    rw [m,LinearMap.mem_ker,LinearMap.comp_apply]
    have w := congrArg b (triple H x y z)
    rw [map_add,map_add,k x y z,add_assoc] at w
    exact add_right_cancel (w.trans (zero_add _).symm)
  exact (show C ∈ (b.comp (bd H 2)).ker from t.ge Submodule.mem_top)

theorem Closed.vanishes (H : Stratified e D i c) (k : Closed e b)
    (v : B₂ ∈ (boundaries H 1 q).baseChange ℂ) : b B₂ = 0 := by
  obtain ⟨r,s⟩ := mem_base.mp v
  obtain ⟨x,_,t⟩ := boundaries_iff.mp r
  obtain ⟨y,_,u⟩ := boundaries_iff.mp s
  have w := k.boundary H (inc x + Complex.I • inc y)
  rw [map_add (bd H 2),map_smul (bd H 2),bd,base_inc,base_inc,t,u,expansion] at w
  exact w

end SymbolComplex.Presentation

end QINilpotent.PaperII
