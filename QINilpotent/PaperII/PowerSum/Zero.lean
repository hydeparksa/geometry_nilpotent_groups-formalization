module

public import QINilpotent.PaperII.PlaneCR.Stationary
public import QINilpotent.PaperII.Separation.Conclusion

/-! Recover the mass at zero from the power sums. Multiplying
by one linear factor for every nonzero value isolates zero,
even if all the other values have arbitrary coincidences. -/
@[expose] public section
namespace QINilpotent.PaperII.PowerSum
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a p : ι → ℂ} {b q : κ → ℂ}

def Equal (a p : ι → ℂ) (b q : κ → ℂ) : Prop :=
  ∀ k : ℕ, ∑ i, p i ^ k * a i = ∑ j, q j ^ k * b j

noncomputable def atZero (a p : ι → ℂ) := ∑ i, if p i = 0 then a i else 0

theorem Equal.kill (h : Equal a p b q) (w : ℂ) :
    Equal (fun i => (p i - w) * a i) p (fun j => (q j - w) * b j) q := by
  intro k
  have t (x y : ℂ) : x ^ k * ((x-w)*y) = x ^ (k+1)*y - w*(x^k*y) := by ring
  simp only [t,Finset.sum_sub_distrib,← Finset.mul_sum,h k,h (k+1)]

theorem Equal.product (h : Equal a p b q) (S : Finset ℂ) :
    Equal (fun i => (∏ w ∈ S, (p i-w)) * a i) p
      (fun j => (∏ w ∈ S, (q j-w)) * b j) q := by
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert w S n ih => simpa only [Finset.prod_insert n,mul_assoc] using ih.kill w

theorem vanish (a p : ι → ℂ) (S : Finset ℂ) (h : ∀ i, p i ≠ 0 → p i ∈ S) :
    ∑ i, (∏ w ∈ S, (p i-w)) * a i = (∏ w ∈ S, -w) * atZero a p := by
  rw [atZero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases z : p i = 0
  · simp [z]
  have v : ∏ w ∈ S, (p i-w) = 0 := Finset.prod_eq_zero (h i z) (sub_self _)
  simp [v,z]

theorem Equal.atZero_eq (h : Equal a p b q) : atZero a p = atZero b q := by
  let S := (Finset.univ.image p ∪ Finset.univ.image q).erase 0
  have e := h.product S 0
  have n : ∏ w ∈ S, -w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w m =>
    neg_ne_zero.mpr (Finset.mem_erase.mp m).1
  simp only [pow_zero,one_mul] at e
  rw [vanish a p S (by intro i t; simp [S,t,Finset.mem_image_of_mem p (Finset.mem_univ i)]),
    vanish b q S (by intro i t; simp [S,t,Finset.mem_image_of_mem q (Finset.mem_univ i)])] at e
  exact mul_left_cancel₀ n e

end QINilpotent.PaperII.PowerSum
