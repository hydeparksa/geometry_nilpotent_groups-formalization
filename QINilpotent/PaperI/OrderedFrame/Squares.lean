module

public import QINilpotent.PaperI.TransportForms.Frame

/-! Paper I §13. Available coordinate squares give separate blocks,
even for the possibly nonsymmetric radical forms. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (F : Transport.Frame T ι)

/-- The off-diagonal entries are already zero on every passive form. -/
def Available (i : ι) : Prop :=
  ∃ s ∈ T.first, ∀ j, T.T (F.e j) (F.e j) s = if j = i then 1 else 0

noncomputable instance decidableAvailable (i : ι) : Decidable (Available F i) :=
  Classical.propDecidable _

abbrev Have := {i : ι // Available F i}
abbrev Miss := {i : ι // ¬ Available F i}

noncomputable def square (i : ι) : U :=
  if h : Available F i then h.choose else 0

theorem square_passive (i : ι) : square F i ∈ T.first := by
  unfold square
  split
  · exact (Exists.choose_spec ‹Available F i›).1
  · exact Submodule.zero_mem _

theorem square_radical (i : ι) : square F i ∈ radical T :=
  first_le_radical T (square_passive F i)

theorem square_diag {i : ι} (h : Available F i) (j : ι) :
    T.T (F.e j) (F.e j) (square F i) = if j = i then 1 else 0 := by
  rw [square,dite_eq_left h]
  exact h.choose_spec.2 j

theorem square_entry {i : ι} (h : Available F i) (j k : ι) :
    T.T (F.e j) (F.e k) (square F i) = if j = i ∧ k = i then 1 else 0 := by
  by_cases hj : j = k
  · subst k
    simp [square_diag F h]
  rw [F.diagonal _ (square_passive F i) _ _ hj,ite_eq_right]
  exact fun hk => hj (hk.1.trans hk.2.symm)

theorem block_left {r : U} (hr : r ∈ radical T) {i j : ι} (hi : Available F i) (h : i ≠ j) :
    T.T (F.e i) (F.e j) r = 0 := by
  have hh := F.commute _ (square_passive F i) r hr i j
  simpa [square_diag F hi,h.symm] using hh

theorem block_right {r : U} (hr : r ∈ radical T) {i j : ι} (hj : Available F j) (h : i ≠ j) :
    T.T (F.e i) (F.e j) r = 0 := by
  have hh := F.commute _ (square_passive F j) r hr i j
  simpa [square_diag F hj,h] using hh

theorem full_symmetry {r : U} (hr : r ∈ radical T)
    (hs : ∀ i j : Miss F, T.T (F.e i) (F.e j) r = T.T (F.e j) (F.e i) r)
    (i j : ι) : T.T (F.e i) (F.e j) r = T.T (F.e j) (F.e i) r := by
  by_cases hij : i = j
  · rw [hij]
  by_cases a : Available F i
  · rw [block_left F hr a hij,block_right F hr a (Ne.symm hij)]
  by_cases b : Available F j
  · rw [block_right F hr b hij,block_left F hr b (Ne.symm hij)]
  exact hs ⟨i,a⟩ ⟨j,b⟩

end Ordered

end QINilpotent.PaperI
