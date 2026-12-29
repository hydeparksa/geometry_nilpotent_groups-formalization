module

public import QINilpotent.PaperII.OrthogonalUnits.Trace

/-! The tests against elementary matrices separate both parts. Equal diagonal entries on a traceless matrix must all vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Signs
variable (s : Signs K I)
variable [Fintype I] [CharZero K]

theorem zero_of_entries (h : X ∈ s.traceless)
    (d : ∀ i j, X i i = X j j) (b : ∀ i j, i ≠ j → X i j = 0) : X = 0 := by
  ext i j
  by_cases a : i = j
  · subst j
    let : Nonempty I := ⟨i⟩
    have e : (Fintype.card I : K) * X i i = 0 := calc
      _ = ∑ _j : I, X i i := by simp
      _ = X.trace := Finset.sum_congr rfl fun j _ => d i j
      _ = 0 := (s.mem_traceless.mp h).2
    exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact b i j a

theorem rot_detect (m : X ∈ s.skews) (i j : I) (h : pairing K I (s.rot i j) X = 0) :
    X j i = 0 := by
  have t := s.skew_entry m i j
  rw [s.pairing_rot,sub_eq_zero] at h
  rw [← h,eq_neg_iff_add_eq_zero,← two_mul] at t
  exact (mul_eq_zero.mp t).resolve_left two_ne_zero

theorem skew_regular : ((pairing K I).restrict s.skews).Nondegenerate := by
  apply pairing_regular
  intro X m h
  ext i j
  exact s.rot_detect m j i (h _ (s.rot_mem j i))

theorem self_regular : ((pairing K I).restrict s.traceless).Nondegenerate := by
  apply pairing_regular
  intro X m h
  apply s.zero_of_entries m
  · intro i j
    exact sub_eq_zero.mp ((pairing_diag i j X).symm.trans (h _ (s.diag_mem i j)))
  intro i j a
  have e := h _ (s.sym_mem a.symm)
  rw [s.pairing_sym,← s.self_entry m j i,← two_mul] at e
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

end Signs

end QINilpotent.PaperII.OrthogonalModel
