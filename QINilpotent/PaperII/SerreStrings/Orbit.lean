module

public import QINilpotent.PaperII.SerreStrings.Through

/-! The orbit of the simple degrees consists of signed roots of multiplicity one, including reflection in a simple root itself. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable [Fintype ι]

inductive RealDegree (A : Datum ι) : (ι → ℤ) → Prop
  | simple (i : ι) : RealDegree A (unit i)
  | step {d : ι → ℤ} (i : ι) : RealDegree A d → RealDegree A (reflect A i d)

theorem RealDegree.neg (h : RealDegree A d) : RealDegree A (-d) := by
  induction h with
  | simple i => simpa only [reflect_unit] using (RealDegree.simple (A := A) i).step i
  | step i _ ih => rw [← reflect_neg]; exact ih.step i

theorem signed_step [CharZero K] (h : finrank K (slice K A d) = 1) (i : ι) :
    finrank K (slice K A (reflect A i d)) = 1 ∨
    finrank K (slice K A (-reflect A i d)) = 1 := by
  by_cases n : d = unit i
  · right
    rw [n,reflect_unit,neg_neg,simple_dimension]
  left
  have t : slice K A d ≠ ⊥ := dimension_pos.mp (h.symm ▸ Nat.zero_lt_one)
  exact (dimension_reflect (away t n)).symm.trans h

theorem RealDegree.signed (K : Type*) [Field K] [CharZero K] (h : RealDegree A d) :
    finrank K (slice K A d) = 1 ∨ finrank K (slice K A (-d)) = 1 := by
  induction h with
  | simple i => exact .inl (simple_dimension _ _ _)
  | step i _ ih =>
    rcases ih with a|a
    · exact signed_step a i
    have e := signed_step a i
    rw [reflect_neg,neg_neg] at e
    exact e.symm

theorem RealDegree.dimension (K : Type*) [Field K] [CharZero K] (h : RealDegree A d)
    (p : 0 ≤ d) : finrank K (slice K A d) = 1 := by
  rcases h.signed K with t|t
  · exact t
  have b : slice K A (-d) ≠ ⊥ := dimension_pos.mp (t.symm ▸ Nat.zero_lt_one)
  exact False.elim (piece_ne_zero b (le_antisymm (neg_nonpos.mpr p) (piece_nonneg b)))

theorem RealDegree.occurs (K : Type*) [Field K] [CharZero K] (h : RealDegree A d)
    (p : 0 ≤ d) : slice K A d ≠ ⊥ :=
  dimension_pos.mp (by rw [h.dimension K p]; exact Nat.zero_lt_one)

end QINilpotent.PaperII.Serre
