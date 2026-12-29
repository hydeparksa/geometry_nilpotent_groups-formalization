module

public import QINilpotent.PaperI.MotionOver.Theorem

/-! The stable space pairs with every stage just as it pairs with itself. -/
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

theorem stable_top : map₂ β (stable F) ⊤ = map₂ β (stable F) (stable F) := by
  have step (n : ℕ) :
      map₂ β (stable F) (chain F n) ≤ map₂ β (stable F) (chain F (n+1)) := by
    have hh := (sup_le_iff.mp (t (stable_le F n))).1
    rw [stable_fixed h,← chain_succ F n,sup_eq_right.mpr (stable_le F _)] at hh
    exact hh
  have hh (n : ℕ) : map₂ β (stable F) ⊤ ≤ map₂ β (stable F) (chain F n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (step n)
  obtain ⟨n,hn⟩ := stabilises h
  have he := hh n
  rw [hn n le_rfl] at he
  exact le_antisymm he (map₂_le_map₂_right le_top)

theorem stable_stage (n : ℕ) :
    map₂ β (stable F) (chain F n) = map₂ β (stable F) (stable F) :=
  le_antisymm ((map₂_le_map₂_right le_top).trans (t.stable_top h).le)
    (map₂_le_map₂_right (stable_le F n))

end TwoLengths

end QINilpotent.PaperI.Scaling
