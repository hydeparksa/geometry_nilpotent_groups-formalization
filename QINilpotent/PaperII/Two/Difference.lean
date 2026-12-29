module

public import QINilpotent.PaperII.Two.Powers

/-! In the good sign case the sum of the two characters is a tangent
term in the product and a square in the difference of the scales. -/
@[expose] public section
namespace QINilpotent.PaperII.Two
open Module Set Bigrading Character
open scoped ContDiff

variable {r : Exponents} {z s t ε f δ M : ℝ} {m n k d : ℕ}

private theorem diff (hd : 0 ≤ δ) (ht : δ ≤ t) (h : t ≤ s) (k : ℕ) :
    δ^k * (s-t) ≤ s^(k+1) - t^(k+1) := by
  have t0 := hd.trans ht
  calc
    _ ≤ s^k * (s-t) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hd (ht.trans h) _) (sub_nonneg.mpr h)
    _ ≤ _ := by
      rw [pow_succ,pow_succ,mul_sub]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 h _) t0) _

theorem difference (hd : 0 ≤ δ) (hs : δ ≤ s) (ht : δ ≤ t) (hk : 0 < k) :
    (δ^(k-1))^2 * (s-t)^2 ≤ (s^k - t^k)^2 := by
  rw [← mul_pow]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  rcases le_total t s with h|h
  · exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hd _) (sub_nonneg.mpr h)) (diff hd ht h k) 2
  rw [← neg_sq,← neg_sq (s^(k+1)-t^(k+1)),← mul_neg,neg_sub,neg_sub]
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hd _) (sub_nonneg.mpr h)) (diff hd hs h k) 2

namespace Exponents

noncomputable def gain (r : Exponents) (δ : ℝ) :=
  (δ*δ)^r.v * (δ^(r.q-1))^2

theorem gain_pos (r : Exponents) (hd : 0 < δ) : 0 < r.gain δ := by
  unfold gain
  positivity

theorem split_pair (r : Exponents) (s t : ℝ) :
    r.pair s t = 2*(s*t)^r.mean + (s*t)^r.v*(s^r.q-t^r.q)^2 := by
  rw [pair,mean,pow_add,mul_pow s t r.q]
  ring

theorem pair_lower (r : Exponents) (hd : 0 ≤ δ) (hs : δ ≤ s) (ht : δ ≤ t) :
    r.gain δ * (s-t)^2 ≤ r.pair s t - 2 - 2*r.mean*(s*t-1) := by
  have s0 := hd.trans hs
  have a : (δ*δ)^r.v ≤ (s*t)^r.v := by gcongr
  have b := difference hd hs ht r.step
  have z := mul_nonneg (hd.trans hs) (hd.trans ht)
  rw [gain,mul_assoc,r.split_pair]
  linarith only [mul_le_mul a b (by positivity) (pow_nonneg z _),
    one_add_mul_sub_le_pow (by linarith : -1 ≤ s*t) r.mean]

theorem pair_abs (r : Exponents) (s t : ℝ) : |r.pair s t| = r.pair |s| |t| := by
  simp only [pair,abs_mul,abs_pow,abs_of_nonneg (add_nonneg (sq_nonneg (s^r.q)) (sq_nonneg (t^r.q)))]
  rw [← abs_pow s r.q,← abs_pow t r.q, sq_abs,sq_abs]

theorem pair_bound (r : Exponents) (hs : |s| ≤ M) (ht : |t| ≤ M) :
    |r.pair s t| ≤ r.pair M M := by
  have hm := (abs_nonneg _).trans hs
  rw [pair_abs,pair,pair]
  gcongr

end Exponents

end QINilpotent.PaperII.Two
