module

public import QINilpotent.PaperII.Two.Difference

/-! The diagonal character determines the sign of the transition terms.
A non-positive value costs a uniform amount in the gap between the
two affine bounds. -/
@[expose] public section
namespace QINilpotent.PaperII.Two
open Module Set Bigrading Character
open scoped ContDiff

variable {r : Exponents} {z s t ε f δ M : ℝ} {m n k d : ℕ}

namespace Exponents

theorem abs_sign (h : ε = 1 ∨ ε = -1) : |ε| = 1 := by rcases h with rfl|rfl <;> simp

theorem sign_one (r : Exponents) : r.sign 1 = 1 := by simp [sign]

theorem sign_abs (r : Exponents) (h : ε = 1 ∨ ε = -1) : |r.sign ε| = 1 := by
  unfold sign
  split
  · simp
  exact abs_sign h

theorem first_le (r : Exponents) (h : ε = 1 ∨ ε = -1) (s t : ℝ) :
    ε*(s*t)^r.k ≤ (|s| * |t|)^r.k := by
  refine (le_abs_self _).trans_eq ?_
  rw [abs_mul,abs_sign h,one_mul,abs_pow,abs_mul]

theorem pair_good (r : Exponents) (h : ε = 1 ∨ ε = -1) (good : 0 < ε*(s*t)^r.k) :
    r.sign ε * r.pair s t = r.pair |s| |t| := by
  have eq : r.sign ε * (s*t)^r.v = (|s| * |t|)^r.v := by
    rw [← abs_mul,sign]
    split
    · rename_i e
      rw [one_mul,e.pow_abs]
    rename_i e
    obtain ⟨k,v⟩ := r.parity.resolve_left e
    rw [k,show (s*t)^3 = s*t*(s*t)^2 by ring,← mul_assoc] at good
    have pos := pos_of_mul_pos_left good (sq_nonneg _)
    rw [v,pow_one,pow_one,← abs_of_pos pos,abs_mul ε,abs_sign h,one_mul]
  rw [pair,pair,← mul_assoc,eq,← abs_pow s r.q,← abs_pow t r.q,sq_abs,sq_abs]

noncomputable def cost (r : Exponents) (δ M : ℝ) :=
  2 * (r.gain δ * (2*M)^2 + r.pair M M + 2)

theorem cost_nonneg (r : Exponents) (hd : 0 < δ) (hm : 0 ≤ M) :
    0 ≤ r.cost δ M := by
  have d := r.gain_pos hd
  unfold cost pair
  positivity

theorem pair_bad (r : Exponents) (h : ε = 1 ∨ ε = -1) (hd : 0 < δ)
    (hs : |s| ≤ M) (ht : |t| ≤ M) (bad : ε*(s*t)^r.k ≤ 0) :
    let D := (|s| * |t|)^r.d
    let L := r.lower D (ε*(s*t)^r.k)
    r.gain δ * (|s| - |t|)^2 ≤ r.sign ε * r.pair s t - 2 - 2*r.mean*(L-1) +
      r.cost δ M * (r.upper D - L) := by
  dsimp only
  have hm := (abs_nonneg _).trans hs
  obtain ⟨le,ab⟩ := r.sign_gap (mul_nonneg (abs_nonneg s) (abs_nonneg t)) bad
  have a : -(r.pair M M) ≤ r.sign ε * r.pair s t := by
    refine (abs_le.mp ?_).1
    rw [abs_mul,r.sign_abs h,one_mul]
    exact r.pair_bound hs ht
  have b : (|s| - |t|)^2 ≤ (2*M)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg s,abs_nonneg t]
  have c := mul_le_mul_of_nonneg_left b (r.gain_pos hd).le
  have t := mul_le_mul_of_nonneg_left (show 1/2 ≤ r.upper ((|s| * |t|)^r.d) -
      r.lower ((|s| * |t|)^r.d) (ε*(s*t)^r.k) by linarith) (r.cost_nonneg hd hm)
  rw [cost] at t ⊢
  linarith only [a,c,t,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) r.mean)
    (show _ - 1 ≤ 0 from sub_nonpos.mpr (le.trans zero_le_one))]

end Exponents

end QINilpotent.PaperII.Two
