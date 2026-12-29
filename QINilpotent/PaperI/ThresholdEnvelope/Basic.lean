module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Growth envelopes and the dyadic product entering the second marking. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold
variable {w : ℝ → ℝ} {a b C : ℝ}

structure Envelope (w : ℝ → ℝ) : Prop where
  pos : ∀ ⦃r⦄, 1 ≤ r → 0 < w r
  mono : MonotoneOn w (Ici 1)
  ratio : AntitoneOn (fun r => w r / r) (Ici 1)

namespace Envelope
variable (h : Envelope w)

include h

theorem le (ha : 1 ≤ a) (hab : a ≤ b) : w a ≤ w b :=
  h.mono ha (ha.trans hab) hab

theorem scale (ha : 1 ≤ a) (hc : 1 ≤ C) : w (C*a) ≤ C * w a := by
  have ab := le_mul_of_one_le_left (zero_le_one.trans ha) hc
  have pos := zero_lt_one.trans_le ha
  have pc := zero_lt_one.trans_le hc
  have hh := (div_le_div_iff₀ (mul_pos pc pos) pos).mp (h.ratio ha (ha.trans ab) ab)
  rw [← mul_assoc,mul_comm (w a)] at hh
  exact le_of_mul_le_mul_right hh pos

theorem twice (ha : 1 ≤ a) : w (2*a) ≤ 2*w a :=
  h.scale ha (by norm_num)

theorem one (ha : 1 ≤ a) : w 1 ≤ w a := h.le le_rfl ha

theorem const_mul (hc : 0 < C) : Envelope (fun r => C*w r) where
  pos _ hr := mul_pos hc (h.pos hr)
  mono := fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (h.mono hx hy hxy) hc.le
  ratio := by
    intro x hx y hy hxy
    simp only [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.ratio hx hy hxy) hc.le

end Envelope

noncomputable def term (w v : ℝ → ℝ) (r : ℝ) := w r * v r / r

noncomputable def dyad (w v : ℝ → ℝ) (n : ℕ) := term w v (2^n)

theorem one_le_two (n : ℕ) : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)

theorem term_pos {v : ℝ → ℝ} (hw : Envelope w) (hv : Envelope v)
    (ha : 1 ≤ a) : 0 < term w v a :=
  div_pos (mul_pos (hw.pos ha) (hv.pos ha)) (zero_lt_one.trans_le ha)

theorem dyad_pos {v : ℝ → ℝ} (hw : Envelope w) (hv : Envelope v)
    (n : ℕ) : 0 < dyad w v n := term_pos hw hv (one_le_two n)

end Threshold

end QINilpotent.PaperI
