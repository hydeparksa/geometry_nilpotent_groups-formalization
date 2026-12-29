module

public import QINilpotent.PaperI.ExampleBlock.Distance

/-! Geometric radii and summable times. The area weight on each scale is exactly the chosen step length times one common scalar. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)

noncomputable def ε := min 1 D.time
noncomputable def R (k : ℕ) := (4:ℝ)^k
noncomputable def root (k : ℕ) := (2:ℝ)^k

theorem ε_pos : 0 < ε := lt_min zero_lt_one D.time_pos
theorem ε_le : ε ≤ 1 := min_le_left _ _
theorem ge (k : ℕ) : 1 ≤ R k := one_le_pow₀ (by norm_num)
theorem pos (k : ℕ) : 0 < R k := zero_lt_one.trans_le (ge k)
theorem root_pos (k : ℕ) : 0 < root k := by unfold root; positivity
theorem root_ge (k : ℕ) : 1 ≤ root k := one_le_pow₀ (by norm_num)
theorem square (k : ℕ) : root k ^ 2 = R k := by
  rw [root,R,← pow_mul,mul_comm,pow_mul]
  norm_num

theorem mono : Monotone R := pow_right_mono₀ (by norm_num : (1:ℝ) ≤ 4)

theorem sum_roots (k : ℕ) : ∑ i ∈ Finset.range k, root i ≤ root k := by
  induction k with
  | zero => simp [root]
  | succ k h =>
    rw [Finset.sum_range_succ,root,root,pow_succ]
    unfold root at h ⊢
    linarith

theorem summable_root : Summable (fun i => (root i)⁻¹) := by
  simp only [root,← inv_pow]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

structure Schedule where
  a : ℕ → ℝ
  d : ℕ → Direction
  bounded : ∀ i, 0 ≤ a i ∧ a i ≤ 1

namespace Schedule
variable (P : Schedule)


noncomputable def t (i : ℕ) := ε * √(P.a i / R i)

theorem nonneg (i : ℕ) : 0 ≤ P.t i := mul_nonneg ε_pos.le (Real.sqrt_nonneg _)

theorem t_le (i : ℕ) : P.t i ≤ (root i)⁻¹ := by
  have h : √(P.a i / R i) ≤ (root i)⁻¹ := by
    refine le_of_sq_le_sq ?_ (inv_nonneg.mpr (root_pos _).le)
    rw [Real.sq_sqrt (div_nonneg (P.bounded i).1 (pos i).le),inv_pow,square,← one_div]
    exact div_le_div_of_nonneg_right (P.bounded _).2 (pos i).le
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ε_le).trans h

theorem small (i : ℕ) : P.t i ≤ D.time := by
  have hm := Real.sqrt_le_one.mpr (div_le_one_of_le₀
    ((P.bounded i).2.trans (ge i)) (pos i).le)
  exact (mul_le_of_le_one_right ε_pos.le hm).trans (min_le_right _ _)

theorem rt (i : ℕ) : R i * P.t i ≤ root i := by
  have h := mul_le_mul_of_nonneg_left (P.t_le i) (pos i).le
  refine h.trans (le_of_eq ?_)
  rw [← square,sq,mul_assoc,mul_inv_cancel₀ (root_pos i).ne',mul_one]

theorem rt₂ (i : ℕ) : R i * P.t i ^ 2 = ε^2 * P.a i := by
  rw [t,mul_pow,Real.sq_sqrt (div_nonneg (P.bounded _).1 (pos _).le),mul_left_comm,
    mul_div_cancel₀ _ (pos _).ne']

theorem summable : Summable P.t := Summable.of_nonneg_of_le P.nonneg P.t_le summable_root

noncomputable def block (i : ℕ) : Block :=
  ⟨R i,ge i,P.t i,P.nonneg i,P.small i,P.d i⟩

noncomputable def twist : Lattice.Twist :=
  ⟨fun i => (P.block i).lower,fun i => (P.block i).continuous_lower⟩

end Schedule

end QINilpotent.PaperI.Examples.Pulse
