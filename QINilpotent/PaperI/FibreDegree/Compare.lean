module

public import QINilpotent.PaperI.FibreDegree.Layers

/-! Different powers cannot dominate each other on the whole positive half-line. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise



theorem compare_degrees {n k : ℕ} (hne : n ≠ k) {b C : ℝ} (hb : 0 ≤ b)
    (h : ∀ r : ℝ, 0 < r → r^n * b ≤ C * r^k) : b = 0 := by
  by_contra he
  have hp := hb.lt_of_ne (Ne.symm he)
  have aux {i j : ℕ} (hi : j < i)
      (a : ∀ r : ℝ, 0 < r → r^i * b ≤ C * r^j) : False := by
    obtain ⟨r,hr⟩ := exists_gt (max 1 (C / b))
    have hu := (le_max_left _ _).trans_lt hr
    have hr' := zero_lt_one.trans hu
    have hc := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hr)
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu.le hi) hb
    rw [pow_succ,mul_assoc] at hh
    have hh' := hh.trans (a r hr')
    rw [mul_comm C] at hh'
    exact hc.not_ge (le_of_mul_le_mul_left hh' (by positivity))
  rcases hne.lt_or_gt with lt|lt
  · apply aux lt
    intro r hr
    have hh := h r⁻¹ (by positivity)
    rw [inv_pow,inv_pow,inv_mul_eq_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity)
      (by positivity),mul_comm b] at hh
    exact hh
  · exact aux lt h

end QINilpotent.PaperI.Geometry
