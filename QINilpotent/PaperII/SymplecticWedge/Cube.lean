module

public import QINilpotent.PaperII.SymplecticWedge.Form

/-! The cube is minus six times the ordered product of the three pairs. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open scoped Submodule

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {u v w y z : L} {M N : Submodule ℝ L}
    {C : Chain L n} {p : Fin n → L} {A : L →L[ℝ] L}
    {x a b c d : L} {r t : ℝ} {w₀ : Fin 6 → L}
namespace Bivector

theorem add (x y : L) (C D : Chain L n) : pair x y (C+D) = pair x y C + pair x y D := by
  simp only [pair,map_add]

theorem mul (x y : L) (r : ℝ) (C : Chain L n) : pair x y (r • C) = r • pair x y C := by
  simp only [pair,map_smul]

theorem pair_zero (x y : L) : pair x y (0 : Chain L n) = 0 := by simp only [pair,map_zero]

theorem act_zero (p : Fin 6 → L) : act p (0 : Chain L n) = 0 := by
  rw [act,pair_zero,pair_zero,pair_zero,smul_zero,add_zero,add_zero]

theorem twice (p : Fin 6 → L) (C : Chain L n) :
    act p (act p C) =
      (-2:ℝ) • pair (p 0) (p 5) (pair (p 1) (p 4) C) +
      (2:ℝ) • pair (p 0) (p 5) (pair (p 2) (p 3) C) +
      (-2:ℝ) • pair (p 1) (p 4) (pair (p 2) (p 3) C) := by
  simp only [act,add,mul,square,commute (p 1) (p 4) (p 0) (p 5),
    commute (p 2) (p 3) (p 0) (p 5),commute (p 2) (p 3) (p 1) (p 4)]
  module

theorem cube (p : Fin 6 → L) (C : Chain L n) :
    act p (act p (act p C)) =
      (-6:ℝ) • pair (p 0) (p 5) (pair (p 1) (p 4) (pair (p 2) (p 3) C)) := by
  rw [twice p C,act]
  simp only [add,mul,square,commute (p 1) (p 4) (p 0) (p 5),
    commute (p 2) (p 3) (p 0) (p 5),commute (p 2) (p 3) (p 1) (p 4),pair_zero]
  module

end Bivector

end QINilpotent.PaperII.Higher
