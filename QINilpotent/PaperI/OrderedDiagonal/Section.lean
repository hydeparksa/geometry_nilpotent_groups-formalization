module

public import QINilpotent.PaperI.OrderedDiagonal.Basis

/-! Changing the section and extending the dual coordinates by zero.
The first kernel then equals the radical, so the ambient image lies
in the first kernel. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (F : Transport.Frame T ι)

noncomputable def corrected (i : ι) : U := F.e i - squaresPart F (F.e i)

theorem corrected_formula (j : ι) : corrected F j = F.e j -
    ∑ i ∈ Finset.univ.erase j, T.T (F.e i) (F.e i) (F.e j) • square F i := by
  rw [corrected,squaresPart_apply]
  congr 1
  have zero := T.skew (F.e j) (F.e j) (F.e j)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),
    show T.T (F.e j) (F.e j) (F.e j) = 0 by linarith,zero_smul,sub_zero]

theorem corrected_x (i j : ι) :
    F.x i (corrected F j) = if i = j then 1 else 0 := by
  rw [corrected,map_sub,F.eval,F.vanish i _ (first_le_radical T (squaresPart_passive F _)),sub_zero]

theorem corrected_p {i : ι} (hi : Available F i) (j : ι) :
    diagonal F i (corrected F j) = 0 := by
  rw [corrected,diagonal_apply,map_sub,squaresPart_diag,ite_eq_left hi,sub_self]

theorem first_iff (h : Reduced T) (all : ∀ i, Available F i) (v : U) :
    v ∈ T.first ↔ ∀ i, F.x i v = 0 := by
  rw [← radical_eq F h all]
  exact ⟨fun hv i => F.vanish _ _ hv,regular_zero F⟩

theorem common_iff (h : Reduced T) (all : ∀ i, Available F i) (v : U) :
    v ∈ T.common ↔ (∀ i, F.x i v = 0) ∧ ∀ i, diagonal F i v = 0 := by
  refine ⟨fun hv => ⟨(first_iff F h all v).mp (T.common_le_first hv),
    fun _ => T.mem_common.mp hv _ _⟩,fun hv => ?_⟩
  have hp := (first_iff F h all v).mpr hv.1
  refine common_of_entries F h (regular_zero F hv.1) fun i j => ?_
  by_cases a : i = j
  · subst j
    exact hv.2 i
  exact F.diagonal _ hp _ _ a

noncomputable def normal (h : Reduced T) (all : ∀ i, Available F i)
    (zero : DistinctZero F) : Diagonal T ι where
  x := F.x
  p := diagonal F
  e := corrected F
  s := square F
  d := F.d
  xe := corrected_x F
  xs i j := F.vanish _ _ (square_radical F j)
  pe i := corrected_p F (all i)
  ps i j := square_diag F (all j) i
  passive := F.passive
  unit i := by rw [diagonal_apply,F.unit,ite_eq_left rfl]
  first := first_iff F h all
  common := common_iff F h all
  tensor := tensor F h all zero

theorem image_first (h : Reduced T) (all : ∀ i, Available F i) {W : Type*}
    (ρ : W → Module.End ℝ U) (img : ∀ X v, ρ X v ∈ radical T) :
    ∀ X v, ρ X v ∈ T.first := by
  rw [← radical_eq F h all]
  exact img

end Ordered

end QINilpotent.PaperI
