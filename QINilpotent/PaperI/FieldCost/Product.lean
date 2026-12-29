module

public import QINilpotent.PaperI.FieldCost.Fields

/-! Finite sums and the product estimate by Hölder at twice the moment exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : ℝ → Ω → ℝ} {a b h : ℝ}

namespace FieldCost

theorem zero : FieldCost μ a (fun _ _ => 0) := by
  refine ⟨fun _ _ _ => MemLp.zero,(Cost.zero a).mono fun _ _ _ _ _ => ?_⟩
  simp

theorem sum {ι : Type*} (s : Finset ι) {x : ι → ℝ → Ω → ℝ}
    (h : ∀ i ∈ s, FieldCost μ a (x i)) :
    FieldCost μ a (fun r ω => ∑ i ∈ s, x i r ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact .add (h j (Finset.mem_insert_self _ _)) (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

theorem mul (hx : FieldCost μ a x) (hy : FieldCost μ b y) :
    FieldCost μ (a+b) (fun r ω => x r ω * y r ω) := by
  obtain ⟨K,hK,k⟩ := hx.cost
  obtain ⟨L,hL,l⟩ := hy.cost
  have hh : Allowance (fun p => K (2*p) * L (2*p)) :=
    ⟨fun p => mul_nonneg (hK.nonneg _) (hL.nonneg _),
      (hK.cost.mul hL.cost hL.nonneg).double⟩
  refine ⟨fun r => (hx.all r).smul (hy.all r),_,hh,fun r hr p hp ht => ?_⟩
  have hp' : 2 ≤ 2*p := hp.trans (le_mul_of_one_le_left' (by norm_num))
  rw [Real.rpow_add (by linarith : 0 < r),mul_mul_mul_comm]
  exact (lp_smul (hx.all r) (hy.all r) ht).trans (mul_le_mul
    (k _ hr _ hp' (finite_twice ht)) (l _ hr _ hp' (finite_twice ht)) lpNorm_nonneg
    (mul_nonneg (hK.nonneg _) (Real.rpow_nonneg (by linarith) _)))

end FieldCost

end QINilpotent.PaperI.Scaling
