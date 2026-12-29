module

public import QINilpotent.PaperII.SerreForm.Bound

/-! A sum of squares along the edges bounds the form from below by its diagonal remainder. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped BigOperators

variable {K ι : Type*} [Field K] [DecidableEq ι] [Fintype ι] {A : Datum ι}
    {d e : ι → ℤ} {o i j : ι} {r b : ℝ} {u v w : ι → ℝ}

namespace Symmetriser
variable (s : Symmetriser A)

noncomputable def edgeTerm (u v : ι → ℝ) (i j : ι) :=
  -(s.scale i * (A.entry i j : ℝ)) * (u i * u j) * (v i - v j)^2

omit [Fintype ι] in
theorem edge_nonneg (p : ∀ i, 0 < u i) (v : ι → ℝ) (i j : ι) :
    0 ≤ s.edgeTerm u v i j := by
  by_cases n : i = j
  · simp [edgeTerm,n]
  apply mul_nonneg _ (sq_nonneg _)
  apply mul_nonneg _ (mul_pos (p i) (p j)).le
  rw [Datum.entry,ite_eq_right n,Int.cast_neg,mul_neg,neg_neg]
  exact mul_nonneg (s.pos i).le (by positivity)

theorem squares (u v : ι → ℝ) :
    2 * s.form (u*v) (u*v) =
      2 * s.form (u*v*v) u + ∑ i, ∑ j, s.edgeTerm u v i j := by
  have t : 2 * s.form (u*v*v) u = s.form (u*v*v) u + s.form u (u*v*v) := by
    rw [two_mul,s.form_symm u]
  rw [t]
  simp only [form,row,Finset.mul_sum,← Finset.sum_add_distrib,Pi.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold edgeTerm
  ring

theorem diagonal_le (p : ∀ i, 0 < u i) (v : ι → ℝ) :
    s.form (u*v*v) u ≤ s.form (u*v) (u*v) := by
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) fun j _ => s.edge_nonneg p v i j
  linarith [s.squares u v]

theorem edge_eq (p : ∀ i, 0 < u i)
    (t : s.form (u*v) (u*v) = s.form (u*v*v) u) (b : A.bond i j ≠ 0) : v i = v j := by
  by_cases e : i = j
  · rw [e]
  have z : ∑ i, ∑ j, s.edgeTerm u v i j = 0 := by linarith [s.squares u v]
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) fun j _ => s.edge_nonneg p v i j)).mp z i (Finset.mem_univ _)
  have f := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => s.edge_nonneg p v i j)).mp h j (Finset.mem_univ _)
  rw [edgeTerm,Datum.entry,ite_eq_right e] at f
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  exact (mul_eq_zero.mp f).resolve_left (mul_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (s.pos i).ne' (by simp [b])))
    (mul_pos (p i) (p j)).ne')

end Symmetriser

end QINilpotent.PaperII.Serre
