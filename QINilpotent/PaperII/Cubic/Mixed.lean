module

public import QINilpotent.PaperII.Cubic.Odd

/-! Along the next even degree the mixed brackets form an arithmetic
progression. Computing its total difference directly by Jacobi shows
that the common difference vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII.Cubic
open Module
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {n i j : ℕ}

include law

theorem progression (h : Level e x y n) (a : i+j = n+1) :
    e.ad (X e x y i) (X e y x j) =
      (i:ℝ) • e.ad (e.ad x y) (Z e x y n) + e.ad x (X e y x (n+1)) := by
  induction i generalizing j with
  | zero =>
    rw [show j = n+1 by omega,Nat.cast_zero,zero_smul,zero_add,X]
  | succ i ih =>
    have t := ExpChart.ad_leibniz law (e.ad x y) (X e x y i) (X e y x j)
    rw [h.mixed i j (by omega),reverse_step law,map_neg,← sub_eq_add_neg] at t
    rw [X,eq_add_of_sub_eq t.symm,ih (j := j+1) (by omega),Nat.cast_succ,add_smul,
      one_smul,← add_assoc,add_comm (e.ad (e.ad x y) (Z e x y n))]

theorem stationary (h : Through e x y n) (g : Through e y x n) :
    e.ad (e.ad x y) (Z e x y n) = 0 := by
  have t := ExpChart.ad_leibniz law (Z e x y n) x y
  have p : e.ad (Z e x y n) x = X e x y (n+1) := odd law h (i := n) (j := 0) le_rfl
  have q : e.ad (Z e x y n) y = -X e y x (n+1) := odd_swap law h g (i := n) (j := 0) le_rfl
  rw [ExpChart.ad_skew law (Z e x y n) (e.ad x y),p,q,map_neg] at t
  have r := progression law (h n le_rfl) (i := n+1) (j := 0) rfl
  rw [show X e y x 0 = y from rfl] at r
  rw [r,add_assoc,add_neg_cancel,add_zero] at t
  have eq := neg_eq_iff_add_eq_zero.mp t
  rw [← one_smul ℝ (e.ad (e.ad x y) (Z e x y n))] at eq
  simp only [smul_smul,mul_one,← add_smul] at eq
  exact (smul_eq_zero.mp eq).resolve_left (by positivity)

theorem mixed (h : Through e x y n) (g : Through e y x n) (a : i+j = n+1) :
    e.ad (X e x y i) (X e y x j) = Z e x y (n+1) := by
  have p := progression law (h n le_rfl) a
  have q := progression law (h n le_rfl) (i := n+1) (j := 0) rfl
  rw [stationary law h g,smul_zero] at p q
  exact p.trans q.symm

end QINilpotent.PaperII.Cubic
