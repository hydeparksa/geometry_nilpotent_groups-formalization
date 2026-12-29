module

public import QINilpotent.PaperI.ExamplePacket.Bounds

/-! The old–new cross term is summable. Only the even part of the new derivative survives the central half-turn, reducing its size by another factor of time. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open Cuts Mark
open scoped RealInnerProductSpace

namespace Law
variable {P : Schedule} (L : Law P)

variable {C K : ℝ} (b : Bounds C) (hK : 1 ≤ K) (h : ∀ s i, ‖P.J s i 1‖ ≤ K)
    {l m : Dual ℝ Plane} (hl : Row l) (hm : Row m)


theorem cancel (M : Space L.T.S) (i : ℕ) (l : Dual ℝ Plane) (x : Hilbert L.μ) :
    ⟪M.P (L.total i l),L.T.S.T (half i) x + x⟫ = 2 * ⟪M.P (L.total i l),x⟫ := by
  have he := L.T.S.iso (half i) (M.P (L.total i l)) x
  rw [← M.comm,L.old] at he
  rw [inner_add_right,he,two_mul]

include b hK h hl hm in
theorem cross (M : Space L.T.S) (i : ℕ) (v : V) :
    |⟪M.P (L.total i l),L.p i v m⟫| ≤ C^2 * K * ‖v‖ * P.t i := by
  let y := L.T.S.T (half i) (L.p i v m) + L.p i v m
  have hc := b.pos
  have ht := P.nonneg i
  have hr := root_pos i
  have hh := (abs_real_inner_le_norm (M.P (L.total i l)) y).trans
    (mul_le_mul ((Threshold.proj_norm _ _).trans (L.total_bound b hl i))
      (L.even b hK h hm i v) (norm_nonneg _) (by positivity))
  unfold y at hh
  rw [L.cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have h₀ := mul_le_mul_of_nonneg_left (P.t_le i) hr.le
  rw [mul_inv_cancel₀ hr.ne'] at h₀
  have h₁ := mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ C^2*K*‖v‖*P.t i by positivity)
  linarith

include b hK h hl hm in
theorem adjust (M : Space L.T.S) (i : ℕ) (v : V) :
    |⟪M.P (L.d i l - L.d₀ i l),L.p i v m⟫| ≤
      (C + D.B*(C+C^2)) * (D.B*K*‖v‖) * P.t i := by
  rw [mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((Threshold.proj_norm _ _).trans (L.compare b hl i)) (L.rate_bound hK h hm i v)
      (norm_nonneg _) (by have := b.pos; have := D.B_pos; positivity))

include b hl hm in
theorem adjust₀ (M : Space L.T.S) (i : ℕ) (v : V) :
    |⟪M.P (L.d i l - L.d₀ i l),L.p₀ i v m⟫| ≤
      (C + D.B*(C+C^2)) * (D.B*‖v‖) * P.t i := by
  rw [mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((Threshold.proj_norm _ _).trans (L.compare b hl i)) (L.frozen_bound hm i v)
      (norm_nonneg _) (by have := b.pos; have := D.B_pos; positivity))

end Law

end QINilpotent.PaperI.Examples.Pulse
