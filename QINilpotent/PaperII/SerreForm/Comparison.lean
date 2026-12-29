module

public import QINilpotent.PaperII.SerreForm.Squares

/-! The row inequalities give a lower bound at the extra node. Equality determines the ratios on every edge. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped BigOperators

variable {K ι : Type*} [Field K] [DecidableEq ι] [Fintype ι] {A : Datum ι}
    {d e : ι → ℤ} {o i j : ι} {r b : ℝ} {u v w : ι → ℝ}

namespace Symmetriser
variable (s : Symmetriser A)

structure Comparison (A : Datum ι) (o : ι) (u : ι → ℝ) : Prop where
  positive : ∀ i, 0 < u i
  extra : u o = 1
  rows : ∀ i, 0 ≤ row A u i

namespace Comparison
variable (c : Comparison A o u)
include c

theorem single (v : ι → ℝ) :
    s.scale o * row A u o * (v o)^2 ≤ s.form (u*v*v) u := by
  let f (i : ι) := (u*v*v) i * (s.scale i * row A u i)
  have p (i : ι) : 0 ≤ f i := by
    change 0 ≤ u i * v i * v i * (s.scale i * row A u i)
    rw [mul_assoc (u i),← pow_two]
    exact mul_nonneg (mul_nonneg (c.positive i).le (sq_nonneg _))
      (mul_nonneg (s.pos i).le (c.rows i))
  have g : s.scale o * row A u o * (v o)^2 = f o := by
    simp [f,c.extra]
    ring
  rw [g]
  exact Finset.single_le_sum (f := f) (fun i _ => p i) (Finset.mem_univ o)

theorem ratios (v : ι → ℝ) :
    s.scale o * row A u o * (v o)^2 ≤ s.form (u*v) (u*v) :=
  (c.single s v).trans (s.diagonal_le c.positive v)

theorem lower (d : ι → ℤ) :
    s.scale o * row A u o * (d o : ℝ)^2 ≤ s.sq d := by
  let v (i : ι) := (d i : ℝ) / u i
  have t := c.ratios s v
  rwa [show u*v = (fun i => (d i : ℝ)) from funext fun i =>
    mul_div_cancel₀ _ (c.positive i).ne',show v o = (d o : ℝ) by simp [v,c.extra]] at t

theorem tight (h : s.sq d = s.scale o * row A u o * (d o : ℝ)^2)
    (b : A.bond i j ≠ 0) : (d i : ℝ) / u i = (d j : ℝ) / u j := by
  let v (i : ι) := (d i : ℝ) / u i
  refine s.edge_eq (v := v) c.positive (le_antisymm ?_ (s.diagonal_le c.positive v)) b
  apply le_trans _ (c.single s v)
  rw [show u*v = (fun i => (d i : ℝ)) from funext fun i =>
    mul_div_cancel₀ _ (c.positive i).ne',show v o = (d o : ℝ) by simp [v,c.extra]]
  exact h.le

end Comparison

end Symmetriser

end QINilpotent.PaperII.Serre
