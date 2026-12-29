module

public import QINilpotent.PaperII.SerreEvaluation.Map

/-! The kernel descends along a whole string. This proves injectivity on every positive-norm component without a separate enumeration of the real roots. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable {o : ι} {u v : Positive K A} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s : Chevalley K A L}
namespace Evaluation
variable (f : Evaluation s)
variable [Fintype ι]

theorem lower_kernel (h : u ∈ slice K A d) (k : f.map u = 0)
    (a : ∃ j, j ≠ i ∧ 0 < d j) (n : ℕ) :
    f.map (((lowering K A i).value ^ n) u) = 0 := by
  induction n with
  | zero => exact k
  | succ n ih =>
    have e : d - n • unit i ≠ unit i := by
      rw [sub_eq_add_neg,← natCast_zsmul,← neg_smul]
      exact line_ne a _
    have t := f.raising i (((lowering K A i).value ^ n) u)
    rw [ih,lie_zero,coeff_zero (lower_pow i h n) e,zero_smul,add_zero] at t
    rw [pow_succ',mul_apply_eq_comp]
    exact t.symm

omit [Fintype ι] in
theorem letter_kernel (h : u ∈ slice K A (unit i)) (k : f.map u = 0) : u = 0 := by
  rw [slice,simple_piece,Submodule.mem_span_singleton] at h
  obtain ⟨c,rfl⟩ := h
  rw [map_smul,f.letter] at k
  have t := (smul_eq_zero.mp k).resolve_right (s.triple i (f.regular i)).e_ne_zero
  rw [t,zero_smul]

theorem real_kernel [CharZero K] (R : Realisation V A o) {d : ι → ℤ} {u : Positive K A}
    (h : u ∈ slice K A d) (k : f.map u = 0) (p : 0 < R.sq d) : u = 0 := by
  by_cases b : slice K A d = ⊥
  · rwa [b,Submodule.mem_bot] at h
  obtain ⟨i,t⟩ := R.descent (piece_nonneg b) p
  by_cases e : d = unit i
  · subst d
    exact f.letter_kernel h k
  have a := away b e
  let n := (mark A i d).toNat
  have eq : (n : ℤ) = mark A i d := Int.toNat_of_nonneg t.le
  let S := through K A a
  have z : u ∈ S.P 0 := by
    change u ∈ slice K A (d + (0:ℤ) • unit i)
    rwa [zero_smul,add_zero]
  have r : ((lowering K A i).value ^ n) u ∈ slice K A (reflect A i d) := by
    rw [reflect,← eq,neg_smul,natCast_zsmul,← sub_eq_add_neg]
    exact lower_pow i h n
  apply S.zero_of_power z (n := n) (by change (n : ℤ) ≤ mark A i d + 2 * 0; omega)
  exact real_kernel R r (f.lower_kernel h k a n) (by rwa [R.sq_reflect])
termination_by (height d).toNat
decreasing_by
  rw [height_reflect]
  have := height_pos b
  omega

end Evaluation

end QINilpotent.PaperII.Serre
