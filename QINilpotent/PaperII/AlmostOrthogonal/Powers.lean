module

public import QINilpotent.PaperII.AlmostOrthogonal.Pairs

/-! Estimate the powers of the square of a finite sum. At each step
sum over just the next two indices. Only the very first summation
costs the cardinality of the set. -/
@[expose] public section
namespace QINilpotent.PaperII

variable {ι A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    {T : ι → A} {b : ι → ι → ℝ} {M d : ℝ}

namespace PairBound

omit [CStarRing A] in
theorem pos (h : PairBound T b M) : 0 < M := zero_lt_one.trans_le h.one_le

omit [CStarRing A] in
theorem two_sums (h : PairBound T b M) (s : Finset ι) (i : ι) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ s, ∑ k ∈ s, x * b i j * b j k ≤ x * M^2 := by
  calc
    _ ≤ ∑ j ∈ s, (x * b i j) * M := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h.sum j s) (mul_nonneg hx (h.nonneg i j))
    _ ≤ x * M * M := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.sum i s) hx) h.pos.le
    _ = _ := by ring

theorem tail (h : PairBound T b M) (s : Finset ι) (n : ℕ) (X : A) (i : ι)
    (hd : 0 ≤ d) (k : ‖X‖ * ‖X * T i‖ ≤ d^2) :
    let S := ∑ j ∈ s, T j
    ‖X * T i * (star S * S)^n‖ ≤ d * M * (M^2)^n := by
  induction n generalizing X i d with
  | zero =>
    simp only [pow_zero,mul_one]
    exact finish k hd (h.single i) h.pos.le
  | succ n ih =>
    let S := ∑ j ∈ s, T j
    let P := (star S * S)^n
    have expand : X * T i * (star S * S)^(n+1) =
        ∑ j ∈ s, ∑ l ∈ s, X * T i * star (T j) * T l * P := by
      rw [pow_succ',← mul_assoc,← mul_assoc]
      have eq : star S = ∑ j ∈ s, star (T j) := map_sum starAddEquiv T s
      change X * T i * star S * S * P = _
      rw [eq,Finset.mul_sum s (fun j => star (T j)),Finset.sum_mul,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul,← Finset.mul_sum]
    change ‖X * T i * (star S * S)^(n+1)‖ ≤ _
    rw [expand,pow_succ,← mul_assoc]
    refine (norm_sum_le _ _).trans (le_trans ?_ (h.two_sums s i
      (mul_nonneg (mul_nonneg hd h.pos.le) (by positivity))))
    refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro l _
    have f := append (append k (h.first i j)) (h.second j l)
    have bd := ih (X * T i * star (T j)) l
      (mul_nonneg (mul_nonneg hd (h.nonneg i j)) (h.nonneg j l)) f
    exact bd.trans_eq (by ring)

theorem power (h : PairBound T b M) (s : Finset ι) (n : ℕ) :
    let S := ∑ j ∈ s, T j
    ‖(star S * S)^(n+1)‖ ≤ (s.card * ‖S‖) * (M^2)^(n+1) := by
  let S := ∑ j ∈ s, T j
  change ‖(star S * S)^(n+1)‖ ≤ _
  have eq : (star S * S)^(n+1) = ∑ j ∈ s, star S * T j * (star S * S)^n := by
    rw [pow_succ',← Finset.sum_mul,← Finset.mul_sum]
  rw [eq]
  calc
    _ ≤ ∑ _j ∈ s, (‖S‖ * M) * M * (M^2)^n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        h.tail s n (star S) j (mul_nonneg (norm_nonneg _) h.pos.le) ?_)
      calc
        _ ≤ ‖star S‖ * (‖star S‖ * M^2) := mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h.single j) (norm_nonneg _)))
          (norm_nonneg _)
        _ = _ := by rw [norm_star]; ring
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,pow_succ]; dsimp only [S]; ring

/-- The factor containing the number of summands disappears upon
taking arbitrarily large dyadic powers. -/
theorem cotlar (h : PairBound T b M) (s : Finset ι) : ‖∑ j ∈ s, T j‖ ≤ M := by
  let S := ∑ j ∈ s, T j
  have pos := h.pos
  have sqM := sq_pos_of_pos pos
  by_contra! hbad
  have gt : 1 < ‖S‖^2 / M^2 :=
    (one_lt_div sqM).mpr (pow_lt_pow_left₀ hbad pos.le (by decide))
  have large := (tendsto_pow_atTop_atTop_of_one_lt gt).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  obtain ⟨k,hk⟩ := (large.eventually (Filter.eventually_gt_atTop (s.card * ‖S‖))).exists
  have p := h.power s (2^k-1)
  have e : 2^k-1+1 = 2^k := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  change ‖(star S * S)^(2^k-1+1)‖ ≤ (s.card * ‖S‖) * (M^2)^(2^k-1+1) at p
  rw [e,(IsSelfAdjoint.star_mul_self S).norm_pow_two_pow,← CStarRing.norm_sq] at p
  apply not_lt_of_ge _ hk
  change (‖S‖^2 / M^2)^(2^k) ≤ s.card * ‖S‖
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos sqM _)).mpr p

end PairBound
end QINilpotent.PaperII
