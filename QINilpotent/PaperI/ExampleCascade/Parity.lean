module

public import QINilpotent.PaperI.ExampleCascade.Halves
public import QINilpotent.PaperI.ExampleCascade.Near

/-! Translation by a half central period reverses both the leading mode and its derivative, even after inserting all earlier displacements. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)

theorem odd (B : Block) (s : Lattice.Space) (v : V) :
    (B.matrix 0 (Lattice.shift s (e.exp ((1/2:ℝ) • Z))) v).1 = -(B.matrix 0 s v).1 := by
  rw [Block.matrix_apply,Block.matrix_apply,Lattice.shift_rep,
    (evaluation ((D.response_packet _).slice zero)).2,shift_z,show 2*π*(1/2) = π by ring,
    mat_apply,opposite,mat_apply,map_neg]
  rfl

theorem harmonic (p : Plane) (x : ℝ) :
    D.field 0 (p.1+x,p.2) + D.field 0 (p.1+ -x,p.2) = (2 * cos x) • D.field 0 p := by
  ext <;> simp [initial,sin_add,cos_add] <;> ring

noncomputable def frequency (i : ℕ) := 2*π / R i^2

theorem freq_pos (i : ℕ) : 0 < frequency i := div_pos (by positivity) (sq_pos_of_pos (pos _))

namespace Schedule
variable (P : Schedule)


theorem centre (i : ℕ) (s : Ω) (x : ℝ) :
    D.field 0 (angle (P.act (e.exp (x • Z)) s i)) =
      D.field 0 ((angle (s i)).1 + frequency i * x,(angle (s i)).2) := by
  rw [P.act_apply,Block.act,Block.centre,Lattice.shift_rep,(evaluation (D.packet.slice zero)).2,
    shift_z]
  have h : 2*π*((P.block i).r⁻¹^2*x) = frequency i * x := by
    change 2*π*((R i)⁻¹^2*x) = _
    rw [frequency,inv_pow,div_eq_mul_inv]
    ring
  rw [h]
  rfl

theorem mode (i : ℕ) (s : Ω) (x : ℝ) :
    P.lead i (P.act (e.exp (x • Z)) s) + P.lead i (P.act (e.exp ((-x) • Z)) s) =
      (2*cos (frequency i*x)) • P.lead i s := by
  rw [lead,lead,lead,Block.value,Block.value,Block.value,P.centre,P.centre,mul_neg,
    ← smul_add,← smul_add,← map_add,harmonic,map_smul,smul_comm (2*cos _),smul_comm (2*cos _) _]

theorem even_rate {C K : ℝ} (b : Bounds C) (h : ∀ s i, ‖P.J s i 1‖ ≤ K)
    (i : ℕ) (v : V) (s : Ω) :
    ‖P.rate i v (P.act (half i) s) + P.rate i v s‖ ≤
      2 * C * K * ‖v‖ * (P.t i)^2 := by
  let A := P.block i
  let w := P.J s i 1 v
  let u := P.whereAt s i
  let z := Lattice.shift u (e.exp ((1/2:ℝ) • Z))
  rw [rate,rate,P.new_point,P.old_frame le_rfl,← smul_add,norm_smul,
    Real.norm_of_nonneg (P.nonneg _)]
  have he : (A.matrix A.t z w).1 + (A.matrix A.t u w).1 =
      ((A.matrix A.t z w).1 - (A.matrix 0 z w).1) +
      ((A.matrix A.t u w).1 - (A.matrix 0 u w).1) := by
    rw [show (A.matrix 0 z w).1 = -(A.matrix 0 u w).1 from odd A u w]
    abel
  have hh := (norm_add_le _ _).trans (add_le_add (A.variation b z w) (A.variation b u w))
  rw [← he] at hh
  refine (mul_le_mul_of_nonneg_left hh (P.nonneg i)).trans ?_
  have hw : ‖w‖ ≤ K * ‖v‖ := (P.J s i 1).le_of_opNorm_le (h _ _) _
  change P.t i * (C * P.t i * ‖w‖ + C * P.t i * ‖w‖) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hw
    (show 0 ≤ C * P.t i^2 by have := b.pos; positivity)]

end Schedule

end QINilpotent.PaperI.Examples.Pulse
