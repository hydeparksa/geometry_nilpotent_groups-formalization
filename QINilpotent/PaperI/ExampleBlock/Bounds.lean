module

public import QINilpotent.PaperI.ExampleBlock.Lip

/-! One common constant for the packet and its first time variations, uniform in all scales and rotations. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal


structure Bounds (C : ℝ) : Prop where
  ge : 1 ≤ C
  bound : ∀ t, |t| ≤ D.time → ∀ p,
    ‖D.field t p‖ ≤ C ∧ |D.central t p| ≤ C ∧
    ‖D.field t p - D.field 0 p‖ ≤ C * |t|
  diff : ∀ t, |t| ≤ D.time → ∀ z ∈ Icc (0:ℝ) 1, ∀ p,
    ‖D.response t z p - D.response 0 z p‖ ≤ C * |t|

theorem bounds : ∃ C, Bounds C := by
  obtain ⟨a,ha,a'⟩ := D.packet.bounded
  obtain ⟨b,hb,b'⟩ := D.central_packet.bounded
  obtain ⟨c,hc,c'⟩ := D.packet.taylor
  obtain ⟨u,hu,u'⟩ := (D.response_packet 0).taylor
  obtain ⟨w,hw,w'⟩ := (D.response_packet 1).taylor
  refine ⟨a+b+c+u+w,by linarith,?_,?_⟩
  · intro t ht p
    have hs := ht.trans (D.time_le.trans D.ε_le)
    exact ⟨(a' t hs p).trans (by linarith),by rw [← Real.norm_eq_abs]; exact (b' t hs p).trans (by linarith),
      (c' t hs p).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩
  intro t ht z hz p
  have hs := ht.trans (D.time_le.trans D.ε_le)
  rw [D.interpolate,D.interpolate 0,add_sub_add_comm,← smul_sub _ (D.response t 0 p) _,← smul_sub _ (D.response t 1 p) _]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hz.1,Real.norm_of_nonneg (sub_nonneg.mpr hz.2)]
  have l := (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hz.1)).trans (u' t hs p)
  have r := (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans (w' t hs p)
  refine (add_le_add l r).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem Bounds.pos {C : ℝ} (h : Bounds C) : 0 < C := zero_lt_one.trans_le h.ge

namespace Block
variable (B : Block)

variable {C : ℝ} (b : Bounds C)
include b

theorem amplitude {t : ℝ} (ht : |t| ≤ D.time) (s : Lattice.Space) :
    ‖B.value t s‖ ≤ B.r * C := by
  rw [value,norm_smul,Real.norm_of_nonneg B.pos.le,Turn.norm]
  exact mul_le_mul_of_nonneg_left (b.bound _ ht _).1 B.pos.le

theorem taylor (s : Lattice.Space) :
    ‖B.value B.t s - B.value 0 s‖ ≤ B.r * (C * B.t) := by
  rw [value,value,← smul_sub,← map_sub,norm_smul,Real.norm_of_nonneg B.pos.le,Turn.norm]
  simpa only [abs_of_nonneg B.nonneg] using
    mul_le_mul_of_nonneg_left (b.bound _ B.available (angle s)).2.2 B.pos.le

theorem variation (s : Lattice.Space) (v : V) :
    ‖(B.matrix B.t s v).1 - (B.matrix 0 s v).1‖ ≤ C * B.t * ‖v‖ := by
  rw [← Prod.fst_sub,B.matrix_apply,B.matrix_apply,← map_sub ]
  have h := ContinuousLinearMap.le_of_opNorm_le _ (b.diff _ B.available _ B.unit (angle s)) (mat B.d v)
  rw [mat_norm,abs_of_nonneg B.nonneg] at h
  exact (norm_fst_le _).trans (by rw [mat_norm]; exact h)

end Block

end QINilpotent.PaperI.Examples.Pulse
