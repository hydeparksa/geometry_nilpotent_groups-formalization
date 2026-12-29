module

public import QINilpotent.PaperII.SymbolTestChain.Cap

/-! Contraction after insertion. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n j : ℕ} {x y : L} {ξ η : L →L[ℝ] ℝ}
    {C : Chain L n} {B : Chain L (n+1)} {u : Fin n → L}

theorem cap_insert (ξ : L →L[ℝ] ℝ) (x : L) (B : Chain L (n+1)) :
    cap ξ (n+1) (insertAt (n+1) x B) = ξ x • B - insertAt n x (cap ξ n B) := by
  apply ContinuousLinearMap.ext
  intro a
  change B ((wedge ξ a).curryLeft x) = ξ x • B a - B (wedge ξ (a.curryLeft x))
  rw [← map_smul,← map_sub]
  congr 1
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,wedge_apply,Fin.sum_univ_succ,
    sub_apply,smul_apply,wedge_apply,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · rw [Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [remove_cons,ContinuousAlternatingMap.curryLeft_apply_apply,Fin.val_succ,pow_succ,
      mul_neg_one,neg_smul,Matrix.cons_val_succ]

theorem cap_insert_id (h : ξ x = 1) (k : cap ξ n B = 0) :
    cap ξ (n+1) (insertAt (n+1) x B) = B := by
  rw [cap_insert,h,one_smul,k,map_zero]
  exact ContinuousLinearMap.ext fun a => sub_zero (B a)

end SymbolTest

end QINilpotent.PaperII
