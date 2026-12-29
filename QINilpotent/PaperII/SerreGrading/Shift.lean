module

public import QINilpotent.PaperII.SerreGrading.Height

/-! The two operators shift the count of just one letter. The extra scalar is supported on that single generator. -/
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
theorem coeff_zero (h : u ∈ slice K A d) (n : d ≠ unit i) :
    (lowering K A i).coeff u = 0 := by
  refine LinearMap.mem_ker.mp (piece_le (N := (lowering K A i).coeff.ker) ?_ h)
  intro x w
  rw [LinearMap.mem_ker]
  cases w with
  | letter j =>
    rw [coeff_gen,ite_eq_right]
    exact fun e => n (congrArg unit e.symm)
  | bracket _ _ => exact Variation.coeff_lie _ _ _

omit [Fintype ι] in
theorem raise_mem (i : ι) (h : u ∈ slice K A d) :
    ⁅gen K A i,u⁆ ∈ slice K A (d + unit i) := by
  rw [add_comm]
  exact piece_lie (letter_mem _ _ _) h

theorem scalar_mem (i : ι) (h : u ∈ slice K A d) (k : v ∈ slice K A e) :
    (lowering K A i).coeff u • axis K A i v ∈ slice K A (d + e - unit i) := by
  by_cases n : d = unit i
  · rw [n,add_comm,add_sub_cancel_right,marked i k]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ k)
  rw [coeff_zero h n,zero_smul]
  exact Submodule.zero_mem _

theorem Word.lower (i : ι) (h : Word (gen K A) d u) :
    (lowering K A i).value u ∈ slice K A (d - unit i) := by
  induction h with
  | letter j => rw [lower_gen]; exact Submodule.zero_mem _
  | @bracket d e x y hx hy a b =>
    rw [Variation.rule]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_)
      (scalar_mem i (hx.mem K) (hy.mem K))) ?_
    · rw [add_sub_assoc]
      exact piece_lie (hx.mem K) b
    · rw [add_sub_right_comm]
      exact piece_lie a (hy.mem K)
    · rw [add_comm d e]
      exact scalar_mem i (hy.mem K) (hx.mem K)

theorem lower_mem (i : ι) (h : u ∈ slice K A d) :
    (lowering K A i).value u ∈ slice K A (d - unit i) := by
  exact piece_le (N := (slice K A (d - unit i)).comap (lowering K A i).value)
    (fun _ w => Word.lower i w) h

end QINilpotent.PaperII.Serre
