module

public import QINilpotent.PaperII.TableCalculus.Offset

/-! Orthogonal translation by a degree of zero internal weight changes every squared length by the same amount. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace IntegralScale
variable (q : IntegralScale A)

theorem weighted (o : Option ι) (a : Option ι → ℤ) :
    q.size o * mark A o a = ∑ i, a i * (q.size i * A.entry i o) := by
  rw [mark,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm,q.symmetric]

theorem exchange (a b : Option ι → ℤ) :
    ∑ i, a i * (q.size i * mark A i b) = ∑ i, b i * (q.size i * mark A i a) := by
  simp only [q.weighted,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    by rw [q.symmetric,mul_left_comm]

theorem translate (h : InternalZero A δ) (v : ι → ℤ) :
    q.norm (offset δ v) = q.norm δ + q.norm (tuple 0 v) := by
  have vanish : ∑ i, tuple 0 v i * (q.size i * mark A i δ) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    cases i <;> simp [h _]
  have t := q.exchange δ (tuple 0 v)
  rw [vanish] at t
  unfold norm offset
  calc
    _ = ∑ i, (δ i * (q.size i * mark A i δ) + tuple 0 v i * (q.size i * mark A i (tuple 0 v)) -
        δ i * (q.size i * mark A i (tuple 0 v)) - tuple 0 v i * (q.size i * mark A i δ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_eq_add_neg,mark_add,mark_neg,Pi.add_apply,Pi.neg_apply]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,t,vanish,
        sub_zero,sub_zero]

theorem null (h : ∀ i, mark A i δ = 0) : q.norm δ = 0 := by simp [norm,h]

end IntegralScale

end QINilpotent.PaperII.Higher
