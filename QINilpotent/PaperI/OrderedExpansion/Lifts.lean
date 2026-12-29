module

public import QINilpotent.PaperI.OrderedLocal.Rows

/-! Lift each basis vector of the missing block to the radical.
Subtract the available diagonal coordinates before using these lifts
in a tensor expansion. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (F : Transport.Frame T ι)

noncomputable def original (k : Axis F) : U :=
  (show ∃ v, block F v = (axes F k).val from (axes F k).property).choose

theorem original_block (k : Axis F) : block F (original F k) = (axes F k).val :=
  (show ∃ v, block F v = (axes F k).val from (axes F k).property).choose_spec

noncomputable def piece (k : Axis F) : U :=
  let r := remainder F (original F k)
  r - squaresPart F r

theorem piece_mem (k : Axis F) : piece F k ∈ radical T :=
  (radical T).sub_mem (remainder_mem F _) (first_le_radical T (squaresPart_passive F _))

theorem piece_vanish (k : Axis F) (l : Have F) :
    diagonal F l (piece F k) = 0 := by
  rw [piece,diagonal_apply]
  dsimp only
  rw [map_sub,squaresPart_diag,ite_eq_left l.property,sub_self]

theorem square_on_miss (i j : Miss F) (v : U) :
    T.T (F.e i) (F.e j) (squaresPart F v) = 0 := by
  by_cases a : i = j
  · subst j
    rw [squaresPart_diag,ite_eq_right i.property]
  exact F.diagonal _ (squaresPart_passive F v) _ _ (fun h => a (Subtype.ext h))

theorem piece_entry (i j : Miss F) (k : Axis F) :
    T.T (F.e i) (F.e j) (piece F k) = entry F i j k := by
  dsimp only [piece]
  rw [map_sub,square_on_miss,sub_zero,← block_apply,original_block]
  rfl

theorem piece_left (k : Axis F) (l : Have F) (j : ι) :
    T.T (F.e l) (F.e j) (piece F k) = 0 := by
  by_cases a : l.val = j
  · subst j
    exact piece_vanish F k l
  exact block_left F (piece_mem F k) l.property a

theorem piece_right (k : Axis F) (l : Have F) (j : ι) :
    T.T (F.e j) (F.e l) (piece F k) = 0 := by
  by_cases a : l.val = j
  · subst j
    exact piece_vanish F k l
  exact block_right F (piece_mem F k) l.property (Ne.symm a)

noncomputable def diagRead (j : Have F) : Dual ℝ U := (diagonal F j).comp (remainder F)

theorem diagRead_apply (j : Have F) (v : U) :
    diagRead F j v = T.T (F.e j) (F.e j) (remainder F v) := rfl

theorem diagRead_formula (j : Have F) :
    diagRead F j = -slot T (F.e j) (F.e j) -
      ∑ l, diagonal F j (F.e l) • F.x l := by
  apply LinearMap.ext
  intro v
  rw [diagRead,LinearMap.comp_apply,remainder,LinearMap.sub_apply,LinearMap.id_apply,
    map_sub,LinearMap.sub_apply,LinearMap.neg_apply,slot_apply,T.skew,neg_neg,
    regularPart_apply,map_sum,LinearMap.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

end Ordered

end QINilpotent.PaperI
