module

public import QINilpotent.PaperI.ExampleBlock.Bounds

/-! In the coordinates of a later scale, a preceding displacement has length at most a constant times its time and the ratio of the two radii. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal


theorem log_scale (r : ℝ) (g : H) :
    e.exp.symm (scale r g) = δ r (e.exp.symm g) := by
  ext <;> simp [e,chart,δ]
  ring

theorem shrink {r : ℝ} (h : r ∈ Icc (0:ℝ) 1) (v : V) : ‖δ r v‖ ≤ r*‖v‖ := by
  rw [δ,Prod.norm_def,norm_smul,Real.norm_of_nonneg h.1,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (sq_nonneg _),← Real.norm_eq_abs]
  exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le v) h.1)
    (mul_le_mul (by nlinarith [h.1,h.2]) (norm_snd_le v) (norm_nonneg _) h.1)

theorem scale_turn (d : Direction) (r : ℝ) (g : H) :
    scale r (rot d g) = rot d (scale r g) := by
  apply e.exp.symm.injective
  simp [log_scale,mat_apply,δ]

namespace Block
variable (B : Block)

variable {C : ℝ} (b : Bounds C)

include b in
theorem log_bound (p : Plane) :
    ‖e.exp.symm (D.shift B.t p)‖ ≤ (C+C^2)*B.t := by
  obtain ⟨h,hc,_⟩ := b.bound _ B.available p
  have ht := B.nonneg
  have hm : ‖D.move B.t p‖ ≤ C*B.t := by
    rw [Recipe.move,norm_smul,Real.norm_of_nonneg ht,mul_comm]
    exact mul_le_mul_of_nonneg_right h ht
  have hh : B.t ≤ 1 := by
    have := D.cost B.available
    rw [abs_of_nonneg ht] at this
    nlinarith [D.B_one]
  rw [Prod.norm_def]
  apply max_le (hm.trans (by nlinarith [mul_nonneg (sq_nonneg C) ht]))
  change ‖B.t * D.central B.t p + (D.move B.t p).1*(D.move B.t p).2 / 2‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg ht,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have l := (norm_fst_le _).trans hm
  have r := (norm_snd_le _).trans hm
  have hu := mul_le_mul l r (norm_nonneg _) ((norm_nonneg _).trans hm)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hu
  nlinarith [mul_le_mul_of_nonneg_left hc ht,mul_le_mul_of_nonneg_left
    (show B.t^2 ≤ B.t by nlinarith) (sq_nonneg C)]

include b in
theorem previous {A : Block} (h : A.r ≤ B.r) (s : Lattice.Space) :
    length e (B.lower (A.disp s)) ≤ B.r⁻¹ * A.r * ((C+C^2)*A.t) := by
  have hs : B.r⁻¹*A.r ∈ Icc (0:ℝ) 1 := by
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg A.pos.le B.pos.le,(div_le_one B.pos).mpr h⟩
  apply (length_log e _).trans
  simp only [lower,disp,lift,MonoidHom.comp_apply,scale_turn,scale_mul,
    Turn.logarithm,mat_norm,log_scale]
  exact (shrink hs _).trans (mul_le_mul_of_nonneg_left (A.log_bound b _) hs.1)

end Block

end QINilpotent.PaperI.Examples.Pulse
