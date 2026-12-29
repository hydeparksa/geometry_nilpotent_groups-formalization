module

public import QINilpotent.PaperI.ExampleCascade.Parity

/-! Uniform bounds for one packet. Along an actual group increment its variation is controlled by the smaller of the radius and the distance travelled. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)

namespace Schedule
variable (P : Schedule)


variable {C K : ℝ} (b : Bounds C)

include b in
theorem amplitude (i : ℕ) (s : Ω) : ‖P.packet i s‖ ≤ C * (R i * P.t i) := by
  rw [packet,norm_smul,Real.norm_of_nonneg (P.nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((P.block i).amplitude b (P.block i).available _)
    (P.nonneg _)).trans (le_of_eq ?_)
  change P.t i * (R i * C) = _
  ring

include b in
theorem total (n : ℕ) (s : Ω) : ‖∑ i ∈ Finset.range n, P.packet i s‖ ≤ C * root n := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun i => C * root i)
    (fun i _ => (P.amplitude b _ _).trans
      (mul_le_mul_of_nonneg_left (P.rt i) b.pos.le))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_roots n) b.pos.le

theorem rate_bound (h : ∀ s i, ‖P.J s i 1‖ ≤ K) (i : ℕ) (v : V) (s : Ω) :
    ‖P.rate i v s‖ ≤ D.B * K * ‖v‖ * P.t i := by
  rw [rate,norm_smul,Real.norm_of_nonneg (P.nonneg _),mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (P.nonneg _)
  rw [mul_assoc]
  exact ((P.block i).bound (P.block i).available _ _).trans
    (mul_le_mul_of_nonneg_left ((P.J s i 1).le_of_opNorm_le (h _ _) _) D.B_pos.le)

theorem frozen_bound (i : ℕ) (v : V) (s : Ω) :
    ‖P.frozen i v s‖ ≤ D.B * ‖v‖ * P.t i := by
  rw [frozen,norm_smul,Real.norm_of_nonneg (P.nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((P.block i).bound (by rw [abs_zero]; exact D.time_pos.le) _ _) (P.nonneg _)

include b in
theorem variation (i : ℕ) (s : Ω) {r : ℝ} (hr : 1 ≤ r) {g : H} (hg : length e g ≤ r) :
    ‖P.packet i (P.act g s) - P.packet i s‖ ≤
      max (2*C) (D.B * P.K) * P.t i * min (R i) r := by
  have ht := P.nonneg i
  have hp := b.pos
  have hk := (P.bi s i).unit
  have hd := D.B_pos
  have hr' := pos i
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · have hh := (norm_sub_le _ _).trans (add_le_add (P.amplitude b i (P.act g s)) (P.amplitude b i s))
    exact hh.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht) hr'.le))
  rw [packet,packet,P.where_shift,← smul_sub,norm_smul,Real.norm_of_nonneg ht]
  have hi := (P.block i).lip (P.block i).available (P.whereAt s i) (P.u s i g)
  have he : length e (P.u s i g) ≤ P.K * r := by
    simpa only [P.based,inv_one,one_mul] using (P.bi s i).upper 1 g |>.trans
      (mul_le_mul_of_nonneg_left (show length e (1⁻¹*g) ≤ r by simpa) (zero_le_one.trans hk))
  have hl := hi.trans (mul_le_mul_of_nonneg_left he hd.le)
  refine (mul_le_mul_of_nonneg_left hl ht).trans ?_
  rw [← mul_assoc D.B,mul_comm (P.t i),mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ht) (zero_le_one.trans hr)

end Schedule

end QINilpotent.PaperI.Examples.Pulse
