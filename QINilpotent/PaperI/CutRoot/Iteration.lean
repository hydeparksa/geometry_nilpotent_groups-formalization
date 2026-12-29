module

public import QINilpotent.PaperI.CutRoot.Majorant

/-! A norm limit in the real operator algebra. No spectral decomposition is required. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Root
variable (A : (E →L[ℝ] E))

noncomputable def step : ℕ → (E →L[ℝ] E)
  | 0 => 0
  | n+1 => (1 / 2 : ℝ) • (A + step n * step n)

variable {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1)
include hA

theorem bound (n : ℕ) : ‖step A n‖ ≤ b n := by
  induction n with
  | zero => simp [step, b]
  | succ n ih =>
    rw [step, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), b]
    have h := (norm_add_le A _).trans (add_le_add hA <|
      (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) ih))
    linarith

theorem diff (m n : ℕ) (hm : n ≤ m) : ‖step A m - step A n‖ ≤ b m - b n := by
  induction n generalizing m with
  | zero => simpa [step, b] using bound hA m
  | succ n ih =>
    cases m with
    | zero => exact (Nat.not_succ_le_zero _ hm).elim
    | succ m =>
      have hi := ih m (Nat.le_of_succ_le_succ hm)
      set x := step A m
      set y := step A n
      have h : ‖x * x - y * y‖ ≤ (b m - b n) * b m + b n * (b m - b n) := by
        rw [show x*x - y*y = (x-y)*x + y*(x-y) by rw [sub_mul, mul_sub]; abel]
        exact (norm_add_le _ _).trans <| add_le_add
          ((norm_mul_le _ _).trans <| mul_le_mul hi (bound hA m) (norm_nonneg _)
            ((norm_nonneg _).trans hi))
          ((norm_mul_le _ _).trans <| mul_le_mul (bound hA n) hi (norm_nonneg _) (b_nonneg _))
      change ‖(1/2 : ℝ) • (A+x*x) - (1/2 : ℝ) • (A+y*y)‖ ≤
        (1 + b m ^ 2)/2 - (1 + b n ^ 2)/2
      rw [← smul_sub, add_sub_add_left_eq_sub, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith

theorem cauchy : CauchySeq (step A) := by
  refine cauchySeq_of_le_tendsto_0' (fun n => 1 - b n) ?_ ?_
  · intro n m h
    rw [dist_comm, dist_eq_norm]
    exact (diff hA m n h).trans (sub_le_sub (b_le m) le_rfl)
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub converges

end Root

end QINilpotent.PaperI.Cuts
