module

public import QINilpotent.PaperI.BoxInward.Steps

/-! Before subtracting the interpolant, a uniform bound linear in the aspect ratio holds down to arbitrarily small scales. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable {r t a h : ℝ}
variable [Fintype ι] [IsIsometricSMul G G]

theorem Family.box_norm :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ω : Ω) (b : G) {r t : ℝ}, 0 < r → 1 ≤ t →
      ∀ y, ‖M.box f U ω b r t y‖ ≤ B * t * dist 1 y := by
  obtain ⟨A,hA,h⟩ := boxAction_lipschitz f U
  have P := pieceBound_nonneg f
  let L := (clean f).toContinuousLinearMap
  refine ⟨pieceBound f * ‖L‖ * M.K * A,by positivity,?_⟩
  intro ω b r t hr ht y
  have g := h hr ht 1 y
  rw [map_one] at g
  have u := (M.move_lip ω b).dist_le_mul 1 (boxAction f U r t y)
  rw [show M.move ω b 1 = 0 by simp [move],dist_zero_left] at u
  have est := u.trans (mul_le_mul_of_nonneg_left g M.K.coe_nonneg)
  rw [M.box_eq f U _ _ hr]
  refine (stretch_small f (inv_pos.mpr hr) (inv_pos.mpr (zero_lt_one.trans_le ht))
    (inv_le_one_of_one_le₀ ht) _).trans ?_
  have hl := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left est (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ pieceBound f * r⁻¹)).trans_eq ?_
  field_simp

end QINilpotent.PaperI.Geometry
