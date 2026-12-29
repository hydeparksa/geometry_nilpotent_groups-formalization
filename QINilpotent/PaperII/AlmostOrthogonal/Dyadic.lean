module

public import QINilpotent.PaperII.AlmostOrthogonal.Powers
public import Mathlib.Tactic.NormNum

/-! A bound for the ratio of the smaller to the larger scale gives
a uniform bound for all finite sums. The two estimates only need to
be checked in the direction of increasing scale. -/
@[expose] public section
namespace QINilpotent.PaperII

variable {ι A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

namespace PairBound

theorem ratio {i j : ℤ} (h : i ≤ j) :
    (2 : ℝ)^i / 2^j = (1/2 : ℝ)^(i-j).natAbs := by
  rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),one_div,inv_pow,
    ← zpow_natCast,← zpow_neg,Int.natCast_natAbs,abs_of_nonpos (sub_nonpos.mpr h),neg_neg]

variable {T : ℤ → A} {C : ℝ}

theorem symmetric (h : ∀ i j : ℤ, i ≤ j → ‖T i * star (T j)‖ ≤ C * (2^i / 2^j))
    (i j : ℤ) : ‖T i * star (T j)‖ ≤ C * (1/2 : ℝ)^(i-j).natAbs := by
  rcases le_total i j with le|le
  · rw [← ratio le]
    exact h i j le
  · rw [← norm_star,star_mul,star_star,← Int.natAbs_neg (i-j),neg_sub,← ratio le]
    exact h j i le

theorem dyadic (h : ∀ i j : ℤ, i ≤ j → ‖T i * star (T j)‖ ≤ C * (2^i / 2^j))
    (k : ∀ i j : ℤ, i ≤ j → ‖star (T i) * T j‖ ≤ C * (2^i / 2^j)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : Finset ℤ, ‖∑ j ∈ s, T j‖ ≤ K := by
  let B := max C 1
  let f (z : ℤ) := B * (3/4 : ℝ)^z.natAbs
  have B1 : 1 ≤ B := le_max_right _ _
  have B0 := zero_le_one.trans B1
  have hf (z : ℤ) : 0 ≤ f z := mul_nonneg B0 (by positivity)
  have bd (z : ℤ) : C * (1/2 : ℝ)^z.natAbs ≤ (f z)^2 := by
    rw [show f z = B * (3/4 : ℝ)^z.natAbs from rfl,mul_pow,← pow_mul,
      Nat.mul_comm,pow_mul]
    exact mul_le_mul ((le_max_left _ _).trans (le_self_pow₀ B1 (by decide)))
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (sq_nonneg _)
  have sm : Summable f := by
    have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4)
      (by norm_num)).mul_left B
    rw [summable_int_iff_summable_nat_and_neg]
    simpa [f] using And.intro hg hg
  have p : PairBound T (fun i j => f (i-j)) (1 + ∑' z, f z) := by
    refine ⟨le_add_of_nonneg_right (tsum_nonneg hf),fun _ _ => hf _,?_,?_,?_⟩
    · intro i s
      have u := sm.sum_le_tsum (s.image (fun j => i-j)) (fun j _ => hf j)
      rw [Finset.sum_image sub_right_injective.injOn] at u
      exact u.trans (le_add_of_nonneg_left zero_le_one)
    · exact fun i j => (symmetric h i j).trans (bd _)
    · have kk := symmetric (T := fun i => star (T i)) (C := C) (by simpa using k)
      simpa only [star_star] using fun i j => (kk i j).trans (bd _)
  exact ⟨_,p.one_le,p.cotlar⟩

end PairBound
end QINilpotent.PaperII
