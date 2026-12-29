module

public import QINilpotent.PaperII.SymbolTestModule.Finite

/-! Evaluating a character on columns and their derivatives. Membership in
an order is expressed by the equations for all subsequent words. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open FiniteType

variable {V C M : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommMonoid C] [Module ℝ C] [AddCommGroup M] [Module ℂ M]
    [Module ℝ M] [IsScalarTower ℝ ℂ M]
    {X : V →ₗ[ℝ] End ℂ M} {u : C →ₗ[ℝ] M}
    {ξ : V →ₗ[ℝ] ℂ} {w : C →ₗ[ℝ] ℂ}

/-- The extension is arbitrary off homogeneous derivatives. -/
structure Evaluation (X : V →ₗ[ℝ] End ℂ M) (u : C →ₗ[ℝ] M)
    (ξ : V →ₗ[ℝ] ℂ) (w : C →ₗ[ℝ] ℂ) where
  value : ℕ → Dual ℂ M
  eq : ∀ l : List V, ∀ z, value l.length (word X l (u z)) = (l.map ξ).prod * w z

theorem Character.evaluation (h : Character X u ξ w) : Nonempty (Evaluation X u ξ w) := by
  choose v t using h
  exact ⟨v,fun l z => t _ l rfl z⟩

namespace Evaluation

variable (b : Evaluation X u ξ w) {j : ℕ} {a : M}

noncomputable def order (j : ℕ) : Submodule ℝ M where
  carrier := {a | ∀ l : List V,
    b.value (l.length+j) (word X l a) = (l.map ξ).prod * b.value j a}
  zero_mem' := fun _ => by simp
  add_mem' := fun {x y} h g l => by rw [map_add,map_add,h l,g l,map_add,mul_add]
  smul_mem' := fun r x h l => by
    rw [LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower,h l,
      LinearMap.map_smul_of_tower,mul_smul_comm]

theorem start (z : C) : u z ∈ b.order 0 ∧ b.value 0 (u z) = w z := by
  have t : b.value 0 (u z) = w z := by simpa [word] using b.eq [] z
  exact ⟨fun l => by rw [t]; exact b.eq l z,t⟩

theorem step (h : a ∈ b.order j) (v : V) :
    X v a ∈ b.order (j+1) ∧ b.value (j+1) (X v a) = ξ v * b.value j a := by
  have t : b.value (j+1) (X v a) = ξ v * b.value j a := by
    have d := h [v]
    rw [show [v].length + j = j+1 by simp [Nat.add_comm],List.map_singleton,
      List.prod_singleton] at d
    exact d
  refine ⟨fun l => ?_,t⟩
  have d := h (l++[v])
  rw [List.length_append,List.length_singleton,show l.length+1+j = l.length+(j+1) by omega,
    word_append,mul_apply_eq_comp,List.map_append,List.map_singleton,List.prod_append,
    List.prod_singleton,mul_assoc] at d
  rw [t]
  exact d

end Evaluation

end SymbolTest

end QINilpotent.PaperII
