module

public import QINilpotent.PaperII.OrthogonalLayers.FirstCoordinate

/-! For either choice of multiplicity, the prescribed new row gives exactly the squared length of the highest weight. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Serre PeriodicModel
open scoped RealInnerProductSpace

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : Datum ι} {o : ι} {i j : Node o} {q m : ℕ} {e : V} {α : Node o → V}
namespace Coordinates
variable (c : Coordinates A o α e q)
include c

theorem row (hm : q*m = 2) (l : Row A o m) (i : Node o) :
    2 * ⟪(q:ℝ) • e,α i⟫ = ‖(q:ℝ) • e‖ ^ 2 * (A.bond o i.val : ℝ) := by
  rw [real_inner_comm,real_inner_smul_right,c.norm]
  have hq : 0 < q := Nat.pos_of_ne_zero (fun t => by simp [t] at hm)
  by_cases a : A.bond i.val o = 0
  · rw [c.unmarked hq a,A.zero _ _ a,Nat.cast_zero,mul_zero,mul_zero,mul_zero]
  have t : (q:ℝ) * m = 2 := by exact_mod_cast hm
  rw [l i a,c.marked_first a]
  linear_combination -(q:ℝ) * t

theorem length (hm : q*m = 2) (l : Row A o m) (h : A.bond i.val o ≠ 0) :
    2 * ⟪(q:ℝ) • e,α i⟫ / (m:ℝ) = ‖(q:ℝ) • e‖ ^ 2 := by
  have n : m ≠ 0 := by intro z; simp [z] at hm
  rw [c.row hm l,l i h,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr n)]

noncomputable def model (hm : q*m = 2) (l : Row A o m) : Realisation V A o :=
  Realisation.ofWeights A o ((q:ℝ) • e) α (‖(q:ℝ) • e‖^2)
    (by
      have hq : 0 < q := Nat.pos_of_ne_zero (fun t => by simp [t] at hm)
      rw [c.norm]
      positivity)
    le_rfl c.independent.ne_zero c.old c.labels (c.row hm l)

theorem model_independent [Fintype ι] (hm : q*m = 2) (l : Row A o m) :
    (c.model hm l).Independent := by
  apply Realisation.independent_of_base
  have g : (fun i : Node o => (c.model hm l).beta i.val) = fun i => -α i := by
    funext i
    exact dite_eq_right i.property
  rw [g]
  exact c.independent.neg

end Coordinates

end QINilpotent.PaperII.OrthogonalModel
