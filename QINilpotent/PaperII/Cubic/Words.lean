module

public import QINilpotent.Common.LieChart

/-! The exceptional case of red:parity. We absorb the factor one half
into the iterates and number the diagonal words from zero. Reversing
the letters defines the second family of odd words. -/
@[expose] public section
namespace QINilpotent.PaperII.Cubic
open Module
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {n i j : ℕ}

noncomputable def X (e : ExpChart G L) (x y : L) : ℕ → L
  | 0 => x
  | n+1 => e.ad (e.ad x y) (X e x y n)

noncomputable def Z (e : ExpChart G L) (x y : L) (n : ℕ) := e.ad (X e x y n) y

def Relation (e : ExpChart G L) (x y : L) : Prop := e.ad x (e.ad x (e.ad x y)) = 0

structure Level (e : ExpChart G L) (x y : L) (n : ℕ) : Prop where
  mixed : ∀ i j, i+j = n → e.ad (X e x y i) (X e y x j) = Z e x y n
  same : ∀ i j, i+j = n → e.ad (X e x y i) (X e x y j) = 0

def Through (e : ExpChart G L) (x y : L) (n : ℕ) : Prop :=
  ∀ k ≤ n, Level e x y k

include law

theorem initial (x y : L) : Level e x y 0 := by
  constructor
  · intro i j h
    rw [show i = 0 by omega,show j = 0 by omega]
    rfl
  · intro i j h
    rw [show i = 0 by omega,show j = 0 by omega]
    exact ExpChart.ad_self law x

theorem reverse_step (x y : L) (i : ℕ) :
    e.ad (e.ad x y) (X e y x i) = -X e y x (i+1) := by
  rw [X,ExpChart.ad_skew law y x,map_neg,_root_.neg_apply,neg_neg]

theorem reverse (h : Level e x y n) : Z e y x n = - Z e x y n :=
  (ExpChart.ad_skew law _ _).trans (congrArg Neg.neg (h.mixed 0 n (Nat.zero_add _)))

theorem first_relation (h : Relation e x y) : e.ad x (X e x y 1) = 0 := by
  rw [X,X,ExpChart.ad_skew law (e.ad x y) x,map_neg,show e.ad x _ = 0 from h,neg_zero]

end QINilpotent.PaperII.Cubic
