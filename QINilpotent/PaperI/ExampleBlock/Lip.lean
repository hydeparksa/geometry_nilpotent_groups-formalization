module

public import QINilpotent.PaperI.ExampleBlock.Field

/-! Length estimates for the normalised field, both in physical and in unit coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal


namespace Block
variable (B : Block)


theorem lip {t : ℝ} (ht : |t| ≤ D.time) (s : Lattice.Space) (g : H) :
    ‖B.value t (B.act s g) - B.value t s‖ ≤ D.B * length e g := by
  have hh := D.valid (ht.trans D.time_le)
  have line (g : H) (v : V) :
      ‖B.value t (B.act s (g*e.exp v)) - B.value t (B.act s g)‖ ≤ D.B * ‖v‖ := by
    have hl := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (fun x _ => (B.velocity hh (Speed.line e g v x) s).hasDerivWithinAt)
      (fun _ _ => B.bound ht _ v) 1 (right_mem_Icc.mpr zero_le_one)
    simpa [e.zero] using hl
  rw [← div_le_iff₀' D.B_pos,le_length]
  intro _ h
  rw [div_le_iff₀' D.B_pos]
  induction h with
  | start => simp
  | @step x r w v ih =>
    rw [LinearMap.id_apply,mul_add,add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (B.value t (B.act s x)) _).trans
      (add_le_add (line _ _) ih)

theorem at_unit {t : ℝ} (ht : |t| ≤ D.time) (s : Lattice.Space) (g : H) :
    ‖D.field t (angle (Lattice.shift s g)) - D.field t (angle s)‖ ≤ D.B * length e g := by
  let A : Block := ⟨1,le_rfl,0,le_rfl,D.time_pos.le,(false,false)⟩
  have hr : A.lower g = g := by
    change scale (1:ℝ)⁻¹ (rot (false,false) g) = g
    rw [inv_one,scale_one]
    apply e.exp.symm.injective
    simp [mat_apply,linear_apply,Turn.act]
  have h := A.lip ht s g
  rw [value,value,act,hr,← smul_sub,← map_sub,norm_smul,Turn.norm] at h
  simpa only [A,norm_one,one_mul] using h

theorem scaled_lip {t : ℝ} (ht : |t| ≤ D.time) (s : Lattice.Space) (g : H) :
    ‖B.value t (B.act s g) - B.value t s‖ ≤ B.r * (D.B * length e (B.lower g)) := by
  rw [value,value,← smul_sub,← map_sub,norm_smul,Real.norm_of_nonneg B.pos.le,Turn.norm]
  exact mul_le_mul_of_nonneg_left (at_unit ht s _) B.pos.le

end Block

end QINilpotent.PaperI.Examples.Pulse
