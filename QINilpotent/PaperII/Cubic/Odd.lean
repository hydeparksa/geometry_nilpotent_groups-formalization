module

public import QINilpotent.PaperII.Cubic.Words

/-! In odd degree Jacobi moves the index of the diagonal word onto
the other input. The first such bracket defines the next odd word. -/
@[expose] public section
namespace QINilpotent.PaperII.Cubic
open Module
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {n i j : ℕ}

include law

theorem to_end (h : Through e x y n) (a : i+j ≤ n) :
    e.ad (Z e x y i) (X e x y j) = e.ad (Z e x y (i+j)) x := by
  have m : e.ad x (X e y x i) = Z e x y i := (h i (by omega)).mixed 0 i (by omega)
  have s : e.ad x (X e x y j) = 0 := (h j (by omega)).same 0 j (by omega)
  have q := (h _ a).mixed j i (Nat.add_comm _ _)
  have t := ExpChart.ad_leibniz law x (X e y x i) (X e x y j)
  rw [m,s,map_zero,add_zero,ExpChart.ad_skew law (X e y x i),q,map_neg,
    ExpChart.ad_skew law x,neg_neg] at t
  exact t.symm

theorem odd (h : Through e x y n) (a : i+j ≤ n) :
    e.ad (Z e x y i) (X e x y j) = X e x y (i+j+1) := by
  rw [to_end law h a]
  have eq := to_end law h (i := 0) (j := i+j) (by omega)
  rw [Nat.zero_add] at eq
  exact eq.symm

theorem odd_swap (h : Through e x y n) (g : Through e y x n) (a : i+j ≤ n) :
    e.ad (Z e x y i) (X e y x j) = -X e y x (i+j+1) := by
  have eq := odd law g a
  rw [reverse law (h i (by omega)),map_neg,_root_.neg_apply] at eq
  exact neg_eq_iff_eq_neg.mp eq

end QINilpotent.PaperII.Cubic
