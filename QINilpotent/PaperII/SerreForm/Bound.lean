module

public import QINilpotent.PaperII.SerreForm.Form

/-! Criterion and bound for the symmetrised form without choosing Euclidean coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped BigOperators

variable {K ι : Type*} [Field K] [DecidableEq ι] [Fintype ι] {A : Datum ι}
    {d e : ι → ℤ} {o i j : ι} {r b : ℝ} {u v w : ι → ℝ}

namespace Symmetriser
variable (s : Symmetriser A)

theorem shifted (u : ι → ℝ) (i : ι) (t : ℝ) :
    let v := u + t • (fun j => (unit i j : ℝ))
    s.form v v = s.form u u + 2*t*s.scale i * (row A u i+t) := by
  dsimp only
  let e := fun j => (unit i j : ℝ)
  have w : s.form e e = 2*s.scale i := s.sq_unit i
  rw [s.form_add,s.form_symm u,s.form_add,s.form_smul,s.form_smul,
    s.form_symm (fun j => (unit i j : ℝ)) (u + t • e),s.form_add,s.form_smul,w,
    s.form_symm u (fun j => (unit i j : ℝ)),s.form_unit]
  ring

@[simp] theorem sq_reflect (i : ι) (d : ι → ℤ) :
    s.sq (reflect A i d) = s.sq d := by
  have v : (fun j => (reflect A i d j : ℝ)) = (fun j => (d j : ℝ)) +
      (-(mark A i d : ℝ)) • (fun j => (unit i j : ℝ)) := by
    funext j
    simp [reflect,zsmul_eq_mul]
  rw [sq,v,s.shifted,integral_row,add_neg_cancel,mul_zero,add_zero,sq]

theorem descent (m : 0 ≤ d) (p : 0 < s.sq d) : ∃ i, 0 < mark A i d := by
  by_contra! h
  apply p.not_ge
  rw [s.expand]
  refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos ?_
    (mul_nonpos_of_nonneg_of_nonpos (s.pos i).le (by exact_mod_cast h i))
  exact_mod_cast (show 0 ≤ d i from m i)

theorem real [CharZero K] {d : ι → ℤ} (h : slice K A d ≠ ⊥) (p : 0 < s.sq d) : RealDegree A d := by
  obtain ⟨i,u⟩ := s.descent (piece_nonneg h) p
  by_cases n : d = unit i
  · rw [n]
    exact .simple i
  have t := occurs_reflect h n
  have w := real t (by rwa [s.sq_reflect])
  simpa only [reflect_twice] using w.step i
termination_by (height d).toNat
decreasing_by rw [height_reflect]; have := height_pos h; omega

theorem lengths (h : RealDegree A d) : ∃ i, s.sq d = 2*s.scale i := by
  induction h with
  | simple i => exact ⟨i,s.sq_unit i⟩
  | step i _ ih => rw [s.sq_reflect]; exact ih

theorem bound [CharZero K] (h : slice K A d ≠ ⊥) (t : 0 ≤ b)
    (w : ∀ i, 2*s.scale i ≤ b) : s.sq d ≤ b := by
  rcases le_or_gt (s.sq d) 0 with n|p
  · exact n.trans t
  obtain ⟨i,k⟩ := s.lengths (s.real h p)
  exact k.le.trans (w _)

end Symmetriser

end QINilpotent.PaperII.Serre
