module

public import QINilpotent.PaperI.AreaWindow.Basic
public import QINilpotent.PaperI.ListLevel.Powers

/-! Paper I, end of §16. A single polynomial in the moment exponent bounds all the normalised finite sums of dyadic powers. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {A B : ℕ → ℝ≥0∞ → ℝ} {a : ℝ} {p : ℝ≥0∞}

structure ScaleCost (A : ℕ → ℝ≥0∞ → ℝ) : Prop where
  nonneg : ∀ n p, 0 ≤ A n p
  cost : ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → ∀ t : Finset ℕ,
      ∑ n ∈ t, A n p ^ p.toReal ≤ K p ^ p.toReal

theorem two (hp : 2 ≤ p) (ht : p ≠ ∞) : 2 ≤ p.toReal := by
  simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono ht hp

namespace ScaleCost

theorem scale (h : ScaleCost A) (ha : 0 ≤ a) : ScaleCost (fun n p => a * A n p) := by
  obtain ⟨K,k,hk⟩ := h.cost
  refine ⟨fun n p => mul_nonneg ha (h.nonneg n p),_,k.scale ha,fun p hp ht t => ?_⟩
  simp only [Real.mul_rpow ha (h.nonneg _ _),Real.mul_rpow ha (k.nonneg _),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hk p hp ht t) (Real.rpow_nonneg ha _)

theorem add (h : ScaleCost A) (g : ScaleCost B) : ScaleCost (fun n p => A n p + B n p) := by
  obtain ⟨K,k,hk⟩ := h.cost
  obtain ⟨J,j,hj⟩ := g.cost
  refine ⟨fun n p => add_nonneg (h.nonneg n p) (g.nonneg n p),_,
    (k.add j).scale (by norm_num : (0:ℝ) ≤ 2),fun p hp ht t => ?_⟩
  have p1 : 1 ≤ p.toReal := le_trans (by norm_num) (two hp ht)
  have he (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (x+y)^p.toReal ≤ (2:ℝ)^p.toReal * (x^p.toReal+y^p.toReal) := by
    refine (Real.rpow_le_rpow (add_nonneg hx hy) (show x+y ≤ 2*max x y by
      linarith [le_max_left x y,le_max_right x y]) ENNReal.toReal_nonneg).trans ?_
    rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases max_choice x y with h|h
    · rw [h]; exact le_add_of_nonneg_right (by positivity)
    rw [h]; exact le_add_of_nonneg_left (by positivity)
  refine (Finset.sum_le_sum (s := t) fun n _ =>
    he _ _ (h.nonneg n p) (g.nonneg n p)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Real.mul_rpow (by norm_num)
    (add_nonneg (k.nonneg p) (j.nonneg p))]
  exact mul_le_mul_of_nonneg_left ((add_le_add (hk _ hp ht t) (hj _ hp ht t)).trans
    (Real.add_rpow_le_rpow_add (k.nonneg p) (j.nonneg p) p1)) (by positivity)

theorem mono (h : ScaleCost A) (pos : ∀ n p, 0 ≤ B n p)
    (le : ∀ n, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → B n p ≤ A n p) : ScaleCost B := by
  obtain ⟨K,k,hk⟩ := h.cost
  exact ⟨pos,K,k,fun p hp ht t =>
    (Finset.sum_le_sum fun n _ => Real.rpow_le_rpow (pos n p) (le n p hp ht)
      ENNReal.toReal_nonneg).trans (hk p hp ht t)⟩

theorem injective (h : ScaleCost A) {u : ℕ → ℕ} (hu : Function.Injective u) :
    ScaleCost (fun n => A (u n)) := by
  obtain ⟨K,k,hk⟩ := h.cost
  refine ⟨fun _ => h.nonneg _,K,k,fun p hp ht t => ?_⟩
  simpa only [Finset.sum_image hu.injOn] using hk p hp ht (t.image u)

theorem summable (h : ScaleCost A) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    Summable (fun n => A n p ^ p.toReal) := by
  obtain ⟨K,_,hk⟩ := h.cost
  exact summable_of_sum_le (fun n => Real.rpow_nonneg (h.nonneg n p) _) (hk p hp ht)

end ScaleCost

end QINilpotent.PaperI.OneThird
