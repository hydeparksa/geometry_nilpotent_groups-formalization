module

public import QINilpotent.PaperI.JointScale.Basic

/-! Each scale for length eight occurs three times among the ordinary dyadic scales. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {A B : ℕ → ℝ≥0∞ → ℝ} {a : ℝ} {p : ℝ≥0∞}

theorem repeat_three {u : ℕ → ℝ} (pos : ∀ n, 0 ≤ u n) (t : Finset ℕ) :
    ∑ n ∈ t, u (n/3) ≤ 3 * ∑ j ∈ t.image (· / 3), u j := by
  let f := fun n : ℕ => (n/3,n%3)
  have hi : Function.Injective f := by
    intro x y he
    have e₁ : x/3 = y/3 := congrArg Prod.fst he
    have e₂ : x%3 = y%3 := congrArg Prod.snd he
    omega
  have sub : t.image f ⊆ t.image (· / 3) ×ˢ Finset.range 3 := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hn,Finset.mem_range.mpr
      (Nat.mod_lt n (by decide))⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ × ℕ => u z.1)
    sub (fun _ _ _ => pos _)
  rw [Finset.sum_image hi.injOn,Finset.sum_product] at h
  simpa only [f,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat,
    ← Finset.mul_sum] using h

namespace ScaleCost

theorem triples (h : ScaleCost A) : ScaleCost (fun n => A (n/3)) := by
  obtain ⟨K,k,hk⟩ := h.cost
  refine ⟨fun _ => h.nonneg _,_,k.scale (by norm_num : (0:ℝ) ≤ 3),fun p hp ht t => ?_⟩
  have hn := k.nonneg p
  have p1 : 1 ≤ p.toReal := by linarith [two hp ht]
  have h3 : 3 ≤ (3:ℝ)^p.toReal := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 3) p1
  rw [Real.mul_rpow (by norm_num) hn]
  exact (repeat_three (u := fun n => A n p ^ p.toReal)
    (fun n => Real.rpow_nonneg (h.nonneg n p) _) t).trans
    ((mul_le_mul_of_nonneg_left (hk p hp ht _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right h3 (by positivity)))

theorem zero : ScaleCost 0 :=
  ⟨fun _ _ => le_rfl,_,.const 0 le_rfl,fun p hp ht _ => by
    simp [Real.zero_rpow (show p.toReal ≠ 0 by linarith [two hp ht])]⟩

theorem sum {ι : Type*} {u : ι → ℕ → ℝ≥0∞ → ℝ} (t : Finset ι)
    (h : ∀ i ∈ t, ScaleCost (u i)) : ScaleCost (fun n p => ∑ i ∈ t, u i n p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end ScaleCost

end QINilpotent.PaperI.OneThird
