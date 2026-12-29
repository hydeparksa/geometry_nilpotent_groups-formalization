module

public import QINilpotent.PaperII.Cubic.Odd

/-! For two words of the same kind neighbouring brackets differ by a sign.
Acting by the second diagonal word therefore gives twice the end bracket.
This works for all indices at least two, without splitting by parity. -/
@[expose] public section
namespace QINilpotent.PaperII.Cubic
open Module
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {n i j : ℕ}

include law

theorem alternate (h : Level e x y n) (a : i+j = n) :
    e.ad (X e x y (i+1)) (X e x y j) = -e.ad (X e x y i) (X e x y (j+1)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [X,X,← ExpChart.ad_leibniz law,h.same i j a,map_zero]

theorem same_end (h : Through e x y n) (r : Relation e x y) :
    e.ad x (X e x y (n+1)) = 0 := by
  cases n with
  | zero => exact first_relation law r
  | succ n =>
    have t := ExpChart.ad_leibniz law (Z e x y 1) x (X e x y n)
    have z : e.ad x (X e x y n) = 0 := (h n (by omega)).same 0 n (by omega)
    have a : e.ad (Z e x y 1) x = X e x y 2 := odd law h (i := 1) (j := 0) (by omega)
    have b := odd law h (i := 1) (j := n) (by omega)
    rw [Nat.one_add] at b
    rw [z,map_zero,a,b,alternate law (h _ le_rfl) (i := 1) (by omega),
      alternate law (h _ le_rfl) (i := 0) (by omega),neg_neg,show X e x y 0 = x from rfl] at t
    rw [← two_smul ℝ] at t
    exact (smul_eq_zero.mp t.symm).resolve_left (by norm_num)

theorem same (h : Through e x y n) (r : Relation e x y) (a : i+j = n+1) :
    e.ad (X e x y i) (X e x y j) = 0 := by
  induction i generalizing j with
  | zero => rw [show j = n+1 by omega,X]; exact same_end law h r
  | succ i ih =>
    rw [alternate law (h _ le_rfl) (i := i) (j := j) (by omega),ih (j := j+1) (by omega),neg_zero]

end QINilpotent.PaperII.Cubic
