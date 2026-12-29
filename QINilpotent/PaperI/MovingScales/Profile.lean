module

public import QINilpotent.PaperI.MovingProduct.Envelope

/-! Separated radii in geometric progression. The gap between any two consecutive radii pays for the later derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

namespace Radii

variable {m d : ℕ} {κ : ℝ}

structure Spacing (m d : ℕ) (κ : ℝ) : Prop where
  positive : 0 < d
  gain : 0 < κ
  width : m ≤ d
  thin : (m:ℝ) ≤ d * κ

theorem spacing (m : ℕ) (hκ : 0 < κ) : ∃ d, Spacing m d κ := by
  obtain ⟨d,h⟩ := exists_nat_gt ((m:ℝ)/κ)
  refine ⟨d+m+1, Nat.succ_pos _,hκ,by omega,?_⟩
  exact ((div_lt_iff₀ hκ).mp h).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ d+m+1 by omega)) hκ.le)

noncomputable def profile (A t : ℝ) (i : Fin m) := A * t^i.val

variable (s : Spacing m d κ)
include s

theorem jump {R t A L : ℝ} (ht : 1 ≤ t) (h₁ : t^d ≤ A) (h₂ : A * t^d ≤ R)
    {u : Fin m → ℝ} (hL : 1 ≤ L) (hu : profile A t ≤ u)
    (hu' : ∀ i, u i ≤ L * profile A t i) :
    Jump (profile A t) u R κ L t⁻¹ := by
  have ht' := zero_lt_one.trans_le ht
  have hA := (one_le_pow₀ ht).trans h₁
  have ha := zero_lt_one.trans_le hA
  have hr := lt_of_lt_of_le (by positivity : 0 < A * t^d) h₂
  have lo (i : Fin m) : A ≤ profile A t i :=
    le_mul_of_one_le_right ha.le (one_le_pow₀ ht)
  have hi (i : Fin m) : profile A t i * t ≤ A * t^m := by
    rw [profile,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht i.isLt) ha.le
  refine ⟨hr,fun i => hA.trans (lo i),hu,hu',hL,(inv_pos.mpr ht').le,?_,?_,?_⟩
  · intro i
    rw [div_le_iff₀ hr,← div_eq_inv_mul,le_div_iff₀ ht']
    exact (hi i).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht s.width) ha.le).trans h₂)
  · intro i j _
    have hj := ha.trans_le (lo j)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hj _),← div_eq_inv_mul,le_div_iff₀ ht']
    refine (hi i).trans ?_
    have htκ : t^m ≤ (t^d)^κ := by
      rw [← Real.rpow_natCast_mul ht'.le,← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht s.thin
    rw [Real.rpow_add hj,Real.rpow_one]
    exact mul_le_mul (lo j)
      (htκ.trans (Real.rpow_le_rpow (by positivity) (h₁.trans (lo j)) s.gain.le))
      (by positivity) hj.le
  · intro i j h
    rw [div_le_iff₀ (ha.trans_le (lo j)),← div_eq_inv_mul,le_div_iff₀ ht',
      profile,profile,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Fin.lt_def.mp h)) ha.le

end Radii

end QINilpotent.PaperI.Moving
