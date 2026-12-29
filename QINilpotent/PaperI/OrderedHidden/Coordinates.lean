module

public import QINilpotent.PaperI.OrderedHidden.Powers
public import QINilpotent.PaperI.OrderedLocal.Rows
public import QINilpotent.PaperI.LoopRows.Coordinates

/-! The visible coordinates form a measured system. In the equation
for a diagonal lift only pairs of different kinds can contribute. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered
open Traces Transport Loops
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Diagonal T ι)

namespace Diagonal

noncomputable def coordinates : Coordinates T (ι ⊕ ι) where
  e := Sum.elim A.e A.s
  r := Sum.elim A.x A.p
  rest v := by
    have h := A.hidden_mem v
    rw [hidden,LinearMap.sub_apply,LinearMap.id_apply,visible_apply,Finset.sum_add_distrib] at h
    rw [Fintype.sum_sum_type]
    exact h

theorem slot_common (i : ι) {x : U} (hx : x ∈ T.common) : slot T (A.e i) x = 0 :=
  LinearMap.ext fun _ => T.mem_common.mp hx _ _

theorem slot_e (i : ι) : slot T (A.e i) (A.e i) = - A.p i := by
  apply LinearMap.ext
  intro v
  rw [slot_apply,A.row,A.pe,A.xe,ite_eq_left rfl,mul_zero,one_mul,zero_sub,LinearMap.neg_apply]

theorem slot_s (i : ι) : slot T (A.e i) (A.s i) = A.x i := by
  apply LinearMap.ext
  intro v
  rw [slot_apply,A.row,A.ps,A.xs,ite_eq_left rfl,mul_one,zero_mul,sub_zero]

theorem active (i : ι) {z b : ℝ} (lt : z+b < 1) (k l : ι ⊕ ι)
    (ne : T.T (A.e i) (A.coordinates.e k) (A.coordinates.e l) ≠ 0) :
    Sum.elim (fun _ => z) (fun _ => b) k + Sum.elim (fun _ => z) (fun _ => b) l < 1 := by
  rcases k with k|k <;> rcases l with l|l
  · exact (ne (A.vanish i k l)).elim
  · exact lt
  · exact (add_comm _ _).trans_lt lt
  apply (ne _).elim
  change T.T (A.e i) (A.s k) (A.s l) = 0
  rw [A.row,A.xs,A.xs,zero_mul,zero_mul,sub_zero]

end Diagonal

end Ordered

end QINilpotent.PaperI
