module

public import QINilpotent.PaperI.OrderedExpansion.Lifts
public import QINilpotent.PaperI.LoopRows.Coordinates

/-! The missing entries and the available lines exhaust the measured
radical coordinates. The remaining ambiguity lies in the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (F : Transport.Frame T ι)

noncomputable def blockPart (v : U) : U :=
  ∑ k, read F k v • piece F k

theorem blockPart_mem (v : U) : blockPart F v ∈ radical T :=
  Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (piece_mem F k))

theorem blockPart_missing (v : U) (i j : Miss F) :
    T.T (F.e i) (F.e j) (blockPart F v) = block F v i j := by
  rw [blockPart,entry_expansion,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,piece_entry,smul_eq_mul,mul_comm]

theorem blockPart_left (v : U) (l : Have F) (j : ι) :
    T.T (F.e l) (F.e j) (blockPart F v) = 0 := by
  simp [blockPart,map_sum,piece_left F _ l]

theorem blockPart_right (v : U) (l : Have F) (j : ι) :
    T.T (F.e j) (F.e l) (blockPart F v) = 0 := by
  simp [blockPart,map_sum,piece_right F _ l]

theorem squares_read (v : U) :
    ∑ j : Have F, diagRead F j v • square F j = squaresPart F (remainder F v) := by
  rw [squaresPart_apply]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro j hj
  have hn : ¬ Available F j := fun h => hj ⟨⟨j,h⟩,rfl⟩
  simp [square,hn]

theorem reconstruction (h : Reduced T) (v : U) :
    remainder F v - (blockPart F v + squaresPart F (remainder F v)) ∈ T.common := by
  have hs := first_le_radical T (squaresPart_passive F (remainder F v))
  have hr := remainder_mem F v
  refine common_of_entries F h ((radical T).sub_mem hr
    ((radical T).add_mem (blockPart_mem F v) hs)) fun i j => ?_
  rw [map_sub,map_add]
  by_cases a : Available F i
  · rw [blockPart_left F _ ⟨i,a⟩]
    by_cases b : i = j
    · subst j
      rw [squaresPart_diag,ite_eq_left a,zero_add,sub_self]
    rw [block_left F hr a b,block_left F hs a b,zero_add,sub_zero]
  by_cases b : Available F j
  · have ne : i ≠ j := fun e => a (e.symm ▸ b)
    rw [blockPart_right F _ ⟨j,b⟩,block_right F hr b ne,block_right F hs b ne,zero_add,sub_zero]
  rw [blockPart_missing F _ ⟨i,a⟩ ⟨j,b⟩,square_on_miss F ⟨i,a⟩ ⟨j,b⟩,block_apply]
  simp

abbrev Components := ι ⊕ Axis F ⊕ Have F

noncomputable def vectors : Components F → U :=
  Sum.elim F.e (Sum.elim (piece F) (fun j => square F j))

noncomputable def readings : Components F → Dual ℝ U :=
  Sum.elim F.x (Sum.elim (read F) (diagRead F))

noncomputable def coordinates (h : Reduced T) : Loops.Coordinates T (Components F) where
  e := vectors F
  r := readings F
  rest v := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    change v - ((∑ i, F.x i v • F.e i) +
      (blockPart F v + ∑ j : Have F, diagRead F j v • square F j)) ∈ T.common
    rw [← regularPart_apply,squares_read,← sub_sub]
    exact reconstruction F h v

end Ordered

end QINilpotent.PaperI
