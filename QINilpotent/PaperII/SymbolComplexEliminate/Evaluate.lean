module

public import QINilpotent.PaperII.SymbolComplexEliminate.Basis

/-! Orders of evaluation are complex subspaces, and evaluation at a complex letter reads its horizontal coordinate. -/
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
variable (b : Evaluation (D₀.comp i) U (row ξ) (row w)) (h : Normal f D₀ P q U γ)

open FiniteType

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem order_mul {z : J₀} (a : z ∈ b.order j) (t : ℂ) : t • z ∈ b.order j := by
  intro l
  rw [map_smul,map_smul,map_smul,a l,mul_smul_comm]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem startC (C : Vec (Chain L (n+1))) :
    extC U C ∈ b.order 0 ∧ b.value 0 (extC U C) = w C := by
  induction C using vec_induction with
  | real v => rw [extC_inc]; exact b.start v
  | add x y h k =>
    rw [map_add,map_add,map_add,h.2,k.2]
    exact ⟨Submodule.add_mem _ h.1 k.1,rfl⟩
  | mul t x a =>
    rw [map_smul,map_smul,map_smul,a.2]
    exact ⟨order_mul b a.1 t,rfl⟩

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem layerC (H : Stratified e D i c) (hX : Brackets e D₀)
    (u : x' ∈ layer e i k) {z : J₀} (a : z ∈ b.order j) :
    extC D₀ x' z ∈ b.order (j+(k+1)) ∧
      b.value (j+(k+1)) (extC D₀ x' z) = cov H ξ x' * b.value j z := by
  refine sub_induction (motive := fun v => extC D₀ v z ∈ b.order (j+(k+1)) ∧
    b.value (j+(k+1)) (extC D₀ v z) = cov H ξ v * b.value j z) u ?_ ?_ ?_
  · intro x l
    rw [extC_inc]
    exact b.layer H hX l a
  · intro x y h k
    rw [map_add,LinearMap.add_apply,map_add,map_add,h.2,k.2,add_mul]
    exact ⟨Submodule.add_mem _ h.1 k.1,rfl⟩
  intro t x r
  rw [map_smul,LinearMap.smul_apply,map_smul,map_smul,r.2,smul_mul_assoc]
  exact ⟨order_mul b r.1 t,rfl⟩

include h

theorem smallC (l : j < q) (t : B' ∈ degree e D (n+1) j) : extC γ B' = 0 := by
  rw [← expansion B',map_add,map_smul,extC_inc,extC_inc,h.small l (degree_iff.mp t).1,
    h.small l (degree_iff.mp t).2,smul_zero,zero_add]

theorem initialC (t : B' ∈ degree e D (n+1) q) : extC γ B' = extC U B' := by
  rw [← expansion B',map_add,map_smul,map_add,map_smul,extC_inc,extC_inc,extC_inc,extC_inc,
    h.base (degree_iff.mp t).1,h.base (degree_iff.mp t).2]

theorem fixedC (l : q ≤ j) (t : B' ∈ degree e D (n+1) j) :
    extC γ B' = extC γ (base P.P B') := by
  rw [← expansion B',map_add,map_smul,map_add,map_smul,base_inc,base_inc,map_add,map_smul,
    extC_inc,extC_inc,extC_inc,extC_inc,h.fixed l (degree_iff.mp t).1,
    h.fixed l (degree_iff.mp t).2]

end SymbolComplex

end QINilpotent.PaperII
