module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! The scalar majorant for the square-root iteration on the closed unit ball. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

namespace Root

noncomputable def b : ℕ → ℝ
  | 0 => 0
  | n+1 => (1 + b n ^ 2) / 2

theorem b_nonneg (n : ℕ) : 0 ≤ b n := by
  cases n <;> simp only [b] <;> positivity

theorem b_le (n : ℕ) : b n ≤ 1 := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    rw [b]
    nlinarith [b_nonneg n]

theorem mono : Monotone b := by
  apply monotone_nat_of_le_succ
  intro n
  change b n ≤ (1 + b n ^ 2) / 2
  nlinarith [sq_nonneg (1 - b n)]

theorem converges : Tendsto b atTop (𝓝 1) := by
  have h := tendsto_atTop_ciSup mono (show BddAbove (range b) from
    ⟨1, forall_mem_range.mpr b_le⟩)
  have he := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 h)
    (show Tendsto (fun n => b (n + 1)) atTop (𝓝 ((1 + (⨆ i, b i) ^ 2) / 2)) from
      (tendsto_const_nhds.add (h.pow 2)).div_const _)
  have : (⨆ i, b i) = 1 := by nlinarith [sq_nonneg (1 - ⨆ i, b i)]
  rwa [this] at h

end Root

end QINilpotent.PaperI.Cuts
