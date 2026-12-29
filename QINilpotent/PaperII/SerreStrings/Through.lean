module

public import QINilpotent.PaperII.SerreStrings.Symmetry

/-! String symmetry for the Serre presentation away from the single-letter ray. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable [Fintype ι]

omit [Fintype ι] in
theorem line_ne (h : ∃ j, j ≠ i ∧ 0 < d j) (a : ℤ) :
    d + a • unit i ≠ unit i := by
  obtain ⟨j,n,p⟩ := h
  intro t
  have e := congrFun t j
  simp [n] at e
  exact p.ne' e

noncomputable def through (K : Type*) [Field K] (A : Datum ι)
    (h : ∃ j, j ≠ i ∧ 0 < d j) : Ladder K (Positive K A) where
  P a := slice K A (d + a • unit i)
  w := mark A i d
  E := ad K _ (gen K A i)
  F := (lowering K A i).value
  up := by
    intro a x m
    rw [add_smul,one_smul,← add_assoc]
    exact raise_mem i m
  down := by
    intro a x m
    rw [sub_smul,one_smul,← add_sub_assoc]
    exact lower_mem i m
  comm := by
    intro a x m
    rw [ad_apply,ad_apply,lower_ad _ _ _ _ (coeff_zero m (line_ne h a)),
      marked i m,mark_line,sub_add_cancel]
  nilE := fun {_ x} _ => raise_nil i x
  nilF := fun m => lower_nil i m

theorem dimension_reflect [CharZero K] (h : ∃ j, j ≠ i ∧ 0 < d j) :
    finrank K (slice K A d) = finrank K (slice K A (reflect A i d)) := by
  let s := through K A h
  have e : s.P 0 = slice K A d := by
    change slice K A (d + (0:ℤ) • unit i) = _
    rw [zero_smul,add_zero]
  have finite (a) : FiniteDimensional K (s.P a) := finite_piece K _ _
  rw [← e]
  exact s.symmetry (a := 0) (b := -s.w) (zero_add _)

theorem occurs_reflect [CharZero K] (h : slice K A d ≠ ⊥) (n : d ≠ unit i) :
    slice K A (reflect A i d) ≠ ⊥ := by
  rw [← dimension_pos,← dimension_reflect (away h n)]
  exact dimension_pos.mpr h

end QINilpotent.PaperII.Serre
