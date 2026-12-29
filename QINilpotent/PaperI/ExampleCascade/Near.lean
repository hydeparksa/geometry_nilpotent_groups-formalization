module

public import QINilpotent.PaperI.ExampleCascade.Profile

/-! The preceding displacements remain small after dilation. This follows by adding lengths in the new coordinates, without a separate estimate for commutators. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)

namespace Schedule
variable (P : Schedule)


variable {C : ℝ} (b : Bounds C)
include b

theorem shift_bound (s : Ω) (k : ℕ) {n : ℕ} (hn : n ≤ k) :
    length e ((P.block k).lower (P.b s n)) ≤
      (R k)⁻¹ * (C+C^2) * ∑ i ∈ Finset.range n, root i := by
  induction n with
  | zero => simp [P.b_zero]
  | succ n ih =>
    rw [P.next,map_mul,Finset.sum_range_succ,mul_add]
    refine (length_mul e _ _).trans (add_le_add (ih (Nat.le_of_succ_le hn)) ?_)
    refine ((P.block k).previous (A := P.block n) b (mono (Nat.le_of_succ_le hn))
      (P.whereAt s n)).trans ?_
    have he := mul_le_mul_of_nonneg_left (P.rt n) (show 0 ≤ (R k)⁻¹ * (C+C^2) by
      have := pos k; have := b.pos; positivity)
    change (R k)⁻¹ * R n * ((C+C^2)*P.t n) ≤ _
    exact (le_of_eq (by ring)).trans he

theorem compare (i : ℕ) (s : Ω) :
    ‖P.packet i s - P.lead i s‖ ≤ C + D.B*(C+C^2) := by
  let A := P.block i
  have ht := P.nonneg i
  have hr := pos i
  have hc := b.pos
  have hd := D.B_pos
  have h₁ : P.t i * ‖A.value (P.t i) (P.whereAt s i) - A.value 0 (P.whereAt s i)‖ ≤ C := by
    refine (mul_le_mul_of_nonneg_left (A.taylor b _) ht).trans ?_
    have hm : R i * P.t i^2 ≤ 1 := by
      rw [P.rt₂]
      exact (mul_le_of_le_one_left (P.bounded i).1 (pow_le_one₀ ε_pos.le ε_le)).trans
        (P.bounded i).2
    change P.t i * (R i * (C * P.t i)) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hm hc.le]
  have h₂ : P.t i * ‖A.value 0 (P.whereAt s i) - A.value 0 (s i)‖ ≤ D.B*(C+C^2) := by
    have hz : |(0:ℝ)| ≤ D.time := by rw [abs_zero]; exact D.time_pos.le
    refine (mul_le_mul_of_nonneg_left (A.scaled_lip hz (s i) (P.b s i)) ht).trans ?_
    have h := (P.shift_bound b s i le_rfl).trans (mul_le_mul_of_nonneg_left
      (sum_roots i) (by positivity))
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ P.t i * R i * D.B by positivity)
    change P.t i * (R i * (D.B * _)) ≤ _
    refine (le_of_eq (by ring)).trans (h'.trans ?_)
    have hw := mul_le_mul_of_nonneg_right (P.t_le i) (root_pos i).le
    rw [inv_mul_cancel₀ (root_pos i).ne'] at hw
    refine (le_of_eq ?_).trans (mul_le_of_le_one_left (by positivity) hw)
    field_simp
  rw [packet,lead,← smul_sub,norm_smul,Real.norm_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (A.value 0 (P.whereAt s i)) _) ht).trans ?_
  rw [mul_add]
  exact add_le_add h₁ h₂

end Schedule

end QINilpotent.PaperI.Examples.Pulse
