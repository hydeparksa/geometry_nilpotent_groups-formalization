module

public import QINilpotent.PaperII.SymbolComplexGrading.Lift

/-! Changing from the real frame of differential operators to a homogeneous complex eigenbasis. -/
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
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T : Submodule ℝ (V →L[ℝ] V)} {Y₀ : T} {μ₀ : T →ₗ[ℝ] ℝ}
    {f : SymbolTest.Frame H Y₀ μ₀} {P : Gauge H n} {J₀ : Type*}
    [AddCommGroup J₀] [Module ℂ J₀] [Module ℝ J₀] [IsScalarTower ℝ ℂ J₀]
    {D₀ : L →ₗ[ℝ] End ℂ J₀} {U γ : Chain L (n+1) →ₗ[ℝ] J₀}
    {w : Dual ℂ (Vec (Chain L (n+1)))}

variable {I I' : Type*} [Fintype I] [Fintype I']

omit [FiniteDimensional ℝ L] [Fintype I] in
theorem co_coord (b : Basis I ℝ L) (j : I) : (b.baseChange ℂ).coord j = co (b.coord j) := by
  classical
  apply (b.baseChange ℂ).ext
  intro k
  rw [Basis.coord_apply,Basis.repr_self_apply,Basis.baseChange_apply,
    show (1:ℂ) ⊗ₜ[ℝ] b k = inc (b k) from rfl,co_inc,Basis.coord_apply,Basis.repr_self_apply]
  split <;> simp

theorem con_sum (b : Basis I ℂ (Vec L)) (α : Dual ℂ (Vec L)) (B : Vec (Chain L (n+1))) :
    con n α B = ∑ j, α (b j) • con n (b.coord j) B := by
  have t : α = ∑ j, α (b j) • b.coord j := by
    apply LinearMap.ext
    intro x
    conv_lhs => rw [← b.sum_repr x,map_sum]
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,Basis.coord_apply]
  conv_lhs => rw [t,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,LinearMap.smul_apply]

theorem switch (D₀ : L →ₗ[ℝ] End ℂ J₀) (γ : Chain L n →ₗ[ℝ] J₀)
    (b : Basis I ℂ (Vec L)) (d : Basis I' ℂ (Vec L)) (B : Vec (Chain L (n+1))) :
    ∑ j, extC D₀ (b j) (extC γ (con n (b.coord j) B)) =
      ∑ k, extC D₀ (d k) (extC γ (con n (d.coord k) B)) := by
  simp_rw [con_sum d (b.coord _) B,map_sum,map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => lhs; arg 2; rw [← b.sum_repr (d k)]
  rw [map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,LinearMap.smul_apply,Basis.coord_apply]

theorem closedC (h : ClosedField f D₀ γ) (b : Basis I ℂ (Vec L)) (C : Vec (Chain L (n+2))) :
    extC γ (bd H _ C) + ∑ j, extC D₀ (b j) (extC γ (con _ (b.coord j) C)) = 0 := by
  rw [switch D₀ γ b (f.basis.baseChange ℂ)]
  induction C using vec_induction with
  | real v =>
    have t j : (f.basis.baseChange ℂ) j = inc (f.basis j) :=
      Basis.baseChange_apply ℂ f.basis j
    simp only [bd,base_inc,extC_inc,t,co_coord,con_co]
    exact h v
  | add x y a b =>
    simp only [map_add,Finset.sum_add_distrib]
    rw [add_add_add_comm,a,b,add_zero]
  | mul t x a =>
    simp only [map_smul,← Finset.smul_sum]
    rw [← smul_add,a,smul_zero]

end SymbolComplex

end QINilpotent.PaperII
