module

public import QINilpotent.PaperI.PathGrowth.Scalar

/-! Hölder doubles the exponents of the two inputs once per product. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {f g : I → Ω → ℝ}

namespace WithPower

theorem zero : WithPower μ r a (fun _ _ => 0) :=
  ⟨fun _ _ _ => MemLp.zero,_,.const 0 le_rfl,fun _ _ _ _ _ _ _ => by simp⟩

theorem add (h : WithPower μ r a f) (j : WithPower μ r a g) :
    WithPower μ r a (fun i ω => f i ω + g i ω) := by
  obtain ⟨K,hK,k⟩ := h.estimate
  obtain ⟨L,hL,l⟩ := j.estimate
  refine ⟨fun i => (h.all i).add (j.all i),_,hK.add hL,fun i R hR hi p hp ht => ?_⟩
  rw [add_mul]
  exact (lpNorm_add_le (h.all i p ht) (le_trans (by norm_num) hp)).trans
    (add_le_add (k i R hR hi p hp ht) (l i R hR hi p hp ht))

theorem scale (h : WithPower μ r a f) (c : ℝ) :
    WithPower μ r a (fun i ω => c * f i ω) := by
  obtain ⟨K,hK,k⟩ := h.estimate
  refine ⟨fun i p ht => (h.all i p ht).const_smul c,_,hK.scale (abs_nonneg c),
    fun i R hR hi p hp ht => ?_⟩
  rw [mul_assoc]
  exact (lp_scalar p c (f i)).le.trans (mul_le_mul_of_nonneg_left (k i R hR hi p hp ht)
    (abs_nonneg _))

theorem mul (h : WithPower μ r a f) (j : WithPower μ r b g) :
    WithPower μ r (a+b) (fun i ω => f i ω * g i ω) := by
  obtain ⟨K,hK,k⟩ := h.estimate
  obtain ⟨L,hL,l⟩ := j.estimate
  have hh : Allowance (fun p => K (2*p) * L (2*p)) :=
    ⟨fun p => mul_nonneg (hK.nonneg _) (hL.nonneg _),(hK.cost.mul hL.cost hL.nonneg).double⟩
  refine ⟨fun i => (h.all i).smul (j.all i),_,hh,fun i R hR hi p hp ht => ?_⟩
  have hp' : 2 ≤ 2*p := hp.trans (le_mul_of_one_le_left' (by norm_num))
  rw [Real.rpow_add (by linarith : 0 < R),mul_mul_mul_comm]
  exact (lp_smul (h.all i) (j.all i) ht).trans (mul_le_mul
    (k _ _ hR hi _ hp' (finite_twice ht)) (l _ _ hR hi _ hp' (finite_twice ht)) lpNorm_nonneg
    (mul_nonneg (hK.nonneg _) (Real.rpow_nonneg (by linarith) _)))

theorem sum {J : Type*} (s : Finset J) {x : J → I → Ω → ℝ}
    (h : ∀ j ∈ s, WithPower μ r a (x j)) :
    WithPower μ r a (fun i ω => ∑ j ∈ s, x j i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact .add (h j (Finset.mem_insert_self _ _)) (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

end WithPower

end QINilpotent.PaperI.Detection
