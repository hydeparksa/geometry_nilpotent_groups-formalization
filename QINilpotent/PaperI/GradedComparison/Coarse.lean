module

public import QINilpotent.PaperI.GradedComparison.Probability

/-! Quasi-isometry inequalities for word balls. The last condition is oriented to bound preimages directly. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {G H : Type*} [Group G] [Group H] {B : Set G} {D : Set H} {K : ℕ} {f : G → H}

structure WordQI (B : Set G) (D : Set H) (K : ℕ) (f : G → H) : Prop where
  based : f 1 = 1
  upper : ∀ x y, ∀ n : ℕ, x⁻¹*y ∈ B^n → (f x)⁻¹*f y ∈ D^(K*(n+1))
  lower : ∀ x y, ∀ n : ℕ, (f x)⁻¹*f y ∈ D^n → x⁻¹*y ∈ B^(K*(n+1))
  onto : ∀ y, ∃ g, y⁻¹*f g ∈ D^K

namespace WordQI

theorem lower_one (h : WordQI B D K f) (g : G) (n : ℕ) (a : f g ∈ D^n) :
    g ∈ B^(K*(n+1)) := by
  simpa only [inv_one,one_mul] using h.lower 1 g n (by rw [h.based,inv_one,one_mul]; exact a)

theorem preimage_bound (h : WordQI B D K f) (one : 1 ∈ B)
    {d n : ℕ} {y : H} (hy : y ∈ D^(d*2^n)) {g : G} (hg : y⁻¹*f g ∈ D^K) :
    g ∈ B^((K*(d+K+1))*2^n) := by
  have hh : f g ∈ D^(d*2^n+K) := by
    rw [pow_add]
    simpa only [mul_inv_cancel_left] using Set.mul_mem_mul hy hg
  have le : K*(d*2^n+K+1) ≤ K*(d+K+1)*2^n := by
    rw [mul_assoc,add_mul,add_mul,one_mul]
    have hpos : (1:ℕ) ≤ 2^n := Nat.one_le_pow _ _ (by decide)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ hpos) _) hpos)
  exact Set.pow_subset_pow_right one le (h.lower_one g _ hh)

end WordQI

end QINilpotent.PaperI.Scaling
