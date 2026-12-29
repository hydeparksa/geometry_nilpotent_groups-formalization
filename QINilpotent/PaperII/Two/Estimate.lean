module

public import QINilpotent.PaperII.Two.Signs

/-! A single expression controls both components. The trace term
controls the distance up to the difference of the absolute scales.
The two homology characters control that difference. -/
@[expose] public section
namespace QINilpotent.PaperII.Two
open Module Set Bigrading Character
open scoped ContDiff

variable {r : Exponents} {z s t ε f δ M : ℝ} {m n k d : ℕ}

namespace Exponents

noncomputable def test (r : Exponents) (δ M D T f g : ℝ) :=
  2 * (1 + r.upper D - T) + (r.gain δ)⁻¹ *
    (g - 2 - 2*r.mean*(r.lower D f-1) + r.cost δ M * (r.upper D - r.lower D f))

theorem test_one (r : Exponents) (δ M : ℝ) : r.test δ M 1 2 1 2 = 0 := by
  rw [test,r.lower_one,r.upper_one]
  ring

theorem estimate (r : Exponents) (h : ε = 1 ∨ ε = -1) (hd : 0 < δ)
    (hs : δ ≤ |s|) (ht : δ ≤ |t|) (au : |s| ≤ M) (bt : |t| ≤ M) (T : ℝ) :
    s^2+t^2+2-2*T ≤ r.test δ M ((|s| * |t|)^r.d) T (ε*(s*t)^r.k) (r.sign ε * r.pair s t) := by
  let z := |s| * |t|
  let f := ε*(s*t)^r.k
  have hz : 0 ≤ z := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have a := r.above hz
  have b : r.lower (z^r.d) f ≤ z := below (r.first_le h _ _) hz
  have control : r.gain δ * (|s| - |t|)^2 ≤
      r.sign ε * r.pair s t - 2 - 2*r.mean*(r.lower (z^r.d) f-1) +
        r.cost δ M * (r.upper (z^r.d) - r.lower (z^r.d) f) := by
    rcases le_or_gt f 0 with k|k
    · exact r.pair_bad h hd au bt k
    rw [r.pair_good h k]
    have p := mul_nonneg (r.cost_nonneg hd ((abs_nonneg s).trans au)) (sub_nonneg.mpr (b.trans a))
    have l := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) r.mean)
    unfold z at *
    linarith only [r.pair_lower hd.le hs ht,p,l]
  have c := (le_inv_mul_iff₀ (r.gain_pos hd)).mpr control
  unfold test
  unfold z f at *
  linarith only [c,a,sq_abs s,sq_abs t]

end Exponents

end QINilpotent.PaperII.Two
