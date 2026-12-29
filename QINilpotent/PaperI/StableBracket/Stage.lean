module

public import QINilpotent.PaperI.StableBracket.First

/-! Sliding the first argument down the residual chain leaves the bracket with its first stage unchanged. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {F : Submodule ℝ U → Submodule ℝ U} {β : U →ₗ[ℝ] U →ₗ[ℝ] W}

open Submodule
variable (h : Monotone F) (t : TwoLengths F β) [FiniteDimensional ℝ U]

namespace TwoLengths
include h t

omit [FiniteDimensional ℝ U] in
theorem lower (n : ℕ) :
    map₂ β (chain F (n+2)) ⊤ ⊔ map₂ β (chain F (n+1)) (chain F 1) ≤
      map₂ β (chain F (n+2)) (chain F 1) := by
  have hh := t (show chain F (n+1) ≤ ⊤ from le_top)
  have he : chain F 1 = F ⊤ := chain_succ F 0
  rw [← chain_succ F (n+1),← he,sup_eq_right.mpr (descending h (by omega : 1 ≤ n+1))] at hh
  exact hh

theorem first_square :
    map₂ β (chain F 1) (chain F 1) = map₂ β (stable F) (stable F) := by
  have hh (n : ℕ) :
      map₂ β (chain F 1) (chain F 1) ≤ map₂ β (chain F (n+1)) (chain F 1) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (sup_le_iff.mp (t.lower h n)).2
  obtain ⟨n,hn⟩ := stabilises h
  have he := hh n
  rw [hn _ (Nat.le_succ _),t.stable_stage h] at he
  exact le_antisymm he (map₂_le_map₂ (stable_le F _) (stable_le F _))

theorem second_top :
    map₂ β (chain F 2) ⊤ = map₂ β (stable F) (stable F) := by
  have he := (sup_le_iff.mp (t.lower h 0)).1
  refine le_antisymm (he.trans ?_) (map₂_le_map₂ (stable_le F _) le_top)
  rw [← t.first_square h]
  exact map₂_le_map₂_left (descending h (by decide : 1 ≤ 0+2))

end TwoLengths

end QINilpotent.PaperI.Scaling
