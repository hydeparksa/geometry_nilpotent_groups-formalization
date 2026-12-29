module

public import QINilpotent.PaperI.EstimateRockland.System

/-! The homogeneous system in the time-letter corollary. All lengths are
multiplied by a common denominator, so the spatial weight may be any
positive integer. The time letter is optional. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module


namespace Heat
open Operator
open FreeAlgebra (lift lift_ι_apply)
variable {ι : Type*}

structure Letters (ι : Type*) where
  weight : ι → ℕ
  positive : ∀ j, 0 < weight j
  unit : ℕ
  unit_pos : 0 < unit
  space : Finset ι
  clock : Option ι
  spatial : ∀ j ∈ space, weight j = unit
  temporal : ∀ j, clock = some j → weight j = unit * 2

namespace Letters
variable (T : Letters ι)

abbrev Other := {j : ι // j ∉ T.space ∧ T.clock ≠ some j}

theorem distinct {j : ι} (h : T.clock = some j) : j ∉ T.space := by
  intro hj
  have eq := T.temporal j h
  rw [T.spatial j hj] at eq
  have := T.unit_pos
  omega

noncomputable def temporalOp : Option ι → Operator ι
  | none => 0
  | some j => FreeAlgebra.ι ℝ j

noncomputable def laplace : Operator ι := ∑ j ∈ T.space, (FreeAlgebra.ι ℝ j)^2

noncomputable def heat : Operator ι := temporalOp T.clock + T.laplace

theorem temporal_weight : Weighted T.weight (T.unit*2) (temporalOp T.clock) := by
  cases h : T.clock with
  | none => intro r; rw [temporalOp,map_zero,smul_zero]
  | some j => rw [← T.temporal j h]; exact Weighted.letter _ _

theorem heat_weight : Weighted T.weight (T.unit*2) T.heat := by
  refine T.temporal_weight.add (Weighted.sum _ fun j hj => ?_)
  rw [← T.spatial j hj]
  exact (Weighted.letter _ _).pow _

variable (p : T.Other → ℕ) (hp : ∀ j, 0 < p j)

noncomputable def rows : Option T.Other → Operator ι
  | none => T.heat
  | some j => (FreeAlgebra.ι ℝ j.val)^p j

def orders : Option T.Other → ℕ
  | none => T.unit*2
  | some j => T.weight j.val * p j

noncomputable def system (hp : ∀ j, 0 < p j) : System T.weight (Option T.Other) where
  row := T.rows p
  order := T.orders p
  positive
    | none => Nat.mul_pos T.unit_pos (Nat.succ_pos 1)
    | some j => Nat.mul_pos (T.positive _) (hp j)
  homogeneous
    | none => T.heat_weight
    | some j => (Weighted.letter _ j.val).pow _

end Letters
end Heat

end QINilpotent.PaperI.Estimates
