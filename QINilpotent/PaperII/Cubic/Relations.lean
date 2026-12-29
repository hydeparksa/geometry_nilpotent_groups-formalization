module

public import QINilpotent.PaperII.Cubic.Same
public import QINilpotent.PaperII.Cubic.Mixed

/-! The bracket table under the two cubic adjoint relations. The proof
runs in both orders of the generators and does not assume a swap map. -/
@[expose] public section
namespace QINilpotent.PaperII.Cubic
open Module
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {n i j : ℕ}

include law

theorem next (h : Through e x y n) (g : Through e y x n) (r : Relation e x y) :
    Through e x y (n+1) := by
  intro k hk
  rcases Nat.eq_or_lt_of_le hk with eq|lt
  · subst k
    exact ⟨fun _ _ => mixed law h g,fun _ _ => same law h r⟩
  exact h k (by omega)

theorem through (r : Relation e x y) (s : Relation e y x) (n : ℕ) :
    Through e x y n ∧ Through e y x n := by
  induction n with
  | zero =>
    constructor <;> intro k h <;> rw [show k = 0 by omega] <;> exact initial law _ _
  | succ n ih => exact ⟨next law ih.1 ih.2 r,next law ih.2 ih.1 s⟩

theorem level (r : Relation e x y) (s : Relation e y x) (n : ℕ) : Level e x y n :=
  (through law r s n).1 _ le_rfl

theorem commuting (r : Relation e x y) (s : Relation e y x) (i j : ℕ) :
    e.ad (Z e x y i) (Z e x y j) = 0 := by
  obtain ⟨h,g⟩ := through law r s (i+j)
  have f : e.ad (Z e x y i) y = -X e y x (i+1) := odd_swap law h g (i := i) (j := 0) (by omega)
  have m := (level law r s (i+j+1)).mixed j (i+1) (by omega)
  rw [show Z e x y j = e.ad (X e x y j) y from rfl,ExpChart.ad_leibniz law,odd law h le_rfl,f,map_neg,m]
  exact add_neg_cancel _

end QINilpotent.PaperII.Cubic
