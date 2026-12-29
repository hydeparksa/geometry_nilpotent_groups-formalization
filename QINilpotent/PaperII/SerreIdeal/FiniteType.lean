module

public import QINilpotent.PaperII.SerreIdeal.Nodes

/-! The original simple weights ensure independence of the enlarged pairs and positivity of the deleted Cartan datum. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι V : Type*} [Field K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DecidableEq ι] [Fintype ι] {o i j : ι} {d e : ι → ℤ} {A : Datum ι}
namespace Realisation
variable (R : Realisation V A o)

theorem independent_of_base (b : LinearIndependent ℝ (fun i : Node o => R.beta i.val)) :
    R.Independent := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  have t := congrArg Prod.fst h
  have u := congrArg Prod.snd h
  rw [Prod.fst_sum] at t
  rw [Prod.snd_sum] at u
  have go : g o = 0 := by
    simpa [simplePair] using t
  by_cases n : i = o
  · rw [n,go]
  have z : ∑ j : Node o, g j.val • R.beta j.val = 0 := by
    rw [sum_nodes (fun j => g j • R.beta j) (by rw [go,zero_smul])]
    exact u
  exact Fintype.linearIndependent_iff.mp b (fun j => g j.val) z ⟨i,n⟩

theorem positive_base (h : R.Independent) : PositiveDatum (A.base o) := by
  intro d t
  have u : ∀ i, insertZero d i * mark A i (insertZero d) ≤ 0 := by
    intro i
    by_cases n : i = o
    · simp [n]
    let j : Node o := ⟨i,n⟩
    change insertZero d j.val * mark A j.val (insertZero d) ≤ 0
    rw [mark_base,insert_node]
    exact t j
  have e : 2 * R.sq (insertZero d) ≤ 0 := by
    rw [R.expand]
    apply Finset.sum_nonpos
    intro i _
    rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (R.positive i).le (by exact_mod_cast u i)
  have w : R.weight (insertZero d) = 0 := by
    simp only [sq,insert_self,Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,add_zero] at e
    apply norm_eq_zero.mp
    nlinarith
  have k : insertZero d = 0 := R.unique h (by simp) (by rw [w]; simp [weight])
  exact funext (fun i => (insert_node d i).symm.trans (congrFun k i.val))

end Realisation

end QINilpotent.PaperII.Serre
