module

public import QINilpotent.PaperII.Bigrading.Words

/-! The bracket table reduces every non-zero word to one of three shapes.
We only need the action of the two generators on these shapes. -/
@[expose] public section
namespace QINilpotent.PaperII.Bigrading
open Module Set Parity
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {z : L}
    {a b : ℤ} {p q : Parity.Degree} {m n : ℕ}

open Cubic

inductive Normal (e : ExpChart G L) (x y : L) : ℤ → ℤ → L → Prop
  | left (n : ℕ) (c : ℝ) : Normal e x y (n+1) n (c • X e x y n)
  | right (n : ℕ) (c : ℝ) : Normal e x y n (n+1) (c • X e y x n)
  | diagonal (n : ℕ) (c : ℝ) : Normal e x y (n+1) (n+1) (c • Z e x y n)

variable (r : Relation e x y) (s : Relation e y x)
include law r s

theorem Normal.swap (h : Normal e x y a b z) : Normal e y x b a z := by
  cases h with
  | left n c => exact .right n c
  | right n c => exact .left n c
  | diagonal n c =>
    have t := Normal.diagonal (e := e) (x := y) (y := x) n (-c)
    rwa [Cubic.reverse law (level law r s n),neg_smul,smul_neg,neg_neg] at t

theorem Normal.first (h : Normal e x y a b z) (nz : e.ad x z ≠ 0) :
    Normal e x y (a+1) b (e.ad x z) := by
  cases h with
  | left n c =>
    have eq : e.ad x (X e x y n) = 0 := (level law r s n).same 0 n (Nat.zero_add _)
    rw [map_smul,eq,smul_zero] at nz
    contradiction
  | right n c =>
    have eq : e.ad x (X e y x n) = Z e x y n := (level law r s n).mixed 0 n (Nat.zero_add _)
    rw [map_smul,eq]
    exact .diagonal n c
  | diagonal n c =>
    have eq : e.ad (Z e x y n) x = X e x y (n+1) :=
      odd law (through law r s n).1 (i := n) (j := 0) le_rfl
    rw [map_smul,ExpChart.ad_skew law,eq,smul_neg,← neg_smul]
    simpa only [Nat.cast_succ] using Normal.left (e := e) (x := x) (y := y) (n+1) (-c)

theorem Word.normal (w : Word e x y a b z) (nz : z ≠ 0) : Normal e x y a b z := by
  induction w with
  | left => simpa [X] using Normal.left (e := e) (x := x) (y := y) 0 1
  | right => simpa [X] using Normal.right (e := e) (x := x) (y := y) 0 1
  | first _ ih => exact (ih (fun h => nz (by rw [h,map_zero]))).first law r s nz
  | second _ ih =>
    have k := ih (fun h => nz (by rw [h,map_zero]))
    exact ((k.swap law r s).first law s r nz).swap law s r

end QINilpotent.PaperII.Bigrading
