module

public import QINilpotent.PaperII.Neutral.Delete

/-! One insertion anticommutes with the boundary when the other entries absorb its brackets. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}

theorem tail_sum {v : Fin (n+2) → L} (h : absorbs e x v) (a : Form L (n+2)) :
    terms e a (Matrix.vecCons x v) = -terms e (a.curryLeft x) v := by
  rw [first_sum h,terms,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_Ici_succ,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [remove_cons,swap_two,ContinuousAlternatingMap.curryLeft_apply_apply]
  rw [show j.succ.val + k.succ.val = j.val + k.val + 2 by simp; omega,
    pow_add,neg_one_sq,mul_one,smul_neg]

theorem boundary_insert (H : Stratified e D i c) {v : Fin (n+1) → L} (h : absorbs e x v) :
    boundaryMap H (n+1) (insertAt (n+1) x (simple v)) =
      -insertAt n x (boundaryMap H n (simple v)) := by
  apply ContinuousLinearMap.ext
  intro a
  change _ = -(insertAt n x (boundaryMap H n (simple v)) a)
  rw [insert_simple,boundary_apply,insert_apply,boundary_apply,simple_apply,simple_apply,ce_apply H]
  cases n with
  | zero =>
    rw [first_sum h,Finset.sum_of_isEmpty,ce_scalar H]
    rfl
  | succ n => rw [ce_apply H,tail_sum h]

theorem boundary_zero (H : Stratified e D i c) (C : Chain L 1) : boundaryMap H 0 C = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  rw [boundary_apply,ce_scalar H,map_zero]
  rfl

end QINilpotent.PaperII.Neutral
