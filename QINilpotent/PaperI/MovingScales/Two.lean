module

public import QINilpotent.PaperI.MovingScales.Profile

/-! Two geometric sequences of radii, starting at unit scale and ending at the prescribed real outer scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

namespace Radii

variable {m d : ℕ} {κ R : ℝ} (s : Spacing m d κ)

noncomputable def width (d : ℕ) := (2:ℝ)^(d+d)

noncomputable def low (d k : ℕ) : Fin m → ℝ :=
  profile (((2:ℝ)^k)^d) (2^k)

noncomputable def high (d : ℕ) (R : ℝ) (k : ℕ) : Fin m → ℝ :=
  profile (R/((2:ℝ)^k)^d) (2^k)

theorem width_pow (d k : ℕ) : width d ^ k = ((2:ℝ)^k)^d * ((2:ℝ)^k)^d := by
  rw [width,← pow_add,← pow_mul,← pow_mul,Nat.mul_comm]

theorem low_eq (d k : ℕ) (i : Fin m) : low d k i = ((2:ℝ)^(d+i.val))^k := by
  rw [low,profile,← pow_add,← pow_mul,← pow_mul,Nat.mul_comm]

theorem high_eq (d k : ℕ) (R : ℝ) (i : Fin m) : high d R k i =
    R * (((2:ℝ)^k)^i.val / ((2:ℝ)^k)^d) := by
  rw [high,profile]
  ring

theorem low_one (d k : ℕ) (i : Fin m) : 1 ≤ low d k i := by
  rw [low_eq]
  exact one_le_pow₀ (one_le_pow₀ (by norm_num))

theorem below {k : ℕ} (h : width d ^ k ≤ R) :
    (low d k : Fin m → ℝ) ≤ high d R k := by
  intro i
  rw [low,high,profile,profile]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr
    ((width_pow d k).symm.le.trans h)) (by positivity)

include s

theorem wide : 1 < width d := one_lt_pow₀ (by norm_num) (by have := s.positive; omega)

theorem low_tends (i : Fin m) : Tendsto (fun k => low d k i) atTop atTop := by
  simp_rw [low_eq]
  exact tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_pow₀ (by norm_num) (by have := s.positive; omega))

theorem upwards {k : ℕ} (h : width d ^ k ≤ R) :
    Jump (low (m := m) d k) (low d (k+1)) R κ (width d) ((2:ℝ)^k)⁻¹ := by
  refine jump s (one_le_pow₀ (by norm_num)) le_rfl ((width_pow d k).symm.le.trans h)
    (wide s).le ?_ ?_
  · intro i
    change low d k i ≤ low d (k+1) i
    rw [low_eq,low_eq,pow_succ]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · intro i
    change low d (k+1) i ≤ width d * low d k i
    rw [low_eq,low_eq,pow_succ',width]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.add_le_add_left
        (i.isLt.le.trans s.width) _)) (by positivity)

theorem middle {k : ℕ} (h : width d ^ k ≤ R) (u : R ≤ width d ^ (k+1)) :
    Jump (low (m := m) d k) (high d R k) R κ (width d) ((2:ℝ)^k)⁻¹ := by
  refine jump s (one_le_pow₀ (by norm_num)) le_rfl ((width_pow d k).symm.le.trans h)
    (wide s).le (below h) ?_
  intro i
  rw [high,profile,profile,← mul_assoc (width d)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity),mul_assoc,← width_pow,← pow_succ']
  exact u

end Radii

end QINilpotent.PaperI.Moving
