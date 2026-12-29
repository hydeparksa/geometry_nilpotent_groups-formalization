module

public import QINilpotent.PaperII.SerreGrading.Shift
public import Mathlib.Algebra.Lie.EngelSubalgebra

/-! The Serre relations put every generator in the Engel subalgebra. In the opposite direction the letter count decreases. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable [Fintype ι]

theorem ad_pow (K : Type*) [Field K] [LieAlgebra K L] (x y : L) (n : ℕ) :
    (ad K L x ^ n) y = iter x n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,ad_apply,iter_step]

omit [DecidableEq ι] [Fintype ι] in
theorem raise_nil (i : ι) (u : Positive K A) :
    ∃ n : ℕ, (ad K _ (gen K A i) ^ n) u = 0 := by
  rw [← LieSubalgebra.mem_engel_iff]
  suffices LieSubalgebra.engel K (gen K A i) = ⊤ by rw [this]; trivial
  apply generates
  intro j
  by_cases e : i = j
  · subst j
    exact LieSubalgebra.self_mem_engel _ _
  rw [LieSubalgebra.mem_engel_iff]
  exact ⟨A.bond i j + 1,(ad_pow K _ _ _).trans (serre K A i j e)⟩

theorem lower_pow (i : ι) (h : u ∈ slice K A d) (n : ℕ) :
    ((lowering K A i).value ^ n) u ∈ slice K A (d - n • unit i) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,add_smul,one_smul,← sub_sub]
    exact lower_mem i ih

theorem lower_nil (i : ι) (h : u ∈ slice K A d) :
    ∃ n : ℕ, ((lowering K A i).value ^ n) u = 0 := by
  let n := (d i).toNat + 1
  refine ⟨n,?_⟩
  have b : slice K A (d - n • unit i) = ⊥ := by
    by_contra hb
    have t : 0 ≤ (d - n • unit i) i := piece_nonneg hb i
    simp [n] at t
    omega
  have m := lower_pow i h n
  rwa [b,Submodule.mem_bot] at m

end QINilpotent.PaperII.Serre
