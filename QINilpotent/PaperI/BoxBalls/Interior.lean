module

public import QINilpotent.PaperI.BoxBalls.Lipschitz

/-! One ordinary ball fits inside every relative box after scaling its radius by the product of the relative factors. -/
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
variable {H} (U : Substitution H) [IsIsometricSMul G G] [Fintype ι]
variable {Q : Set G} {ρ : ℝ}

def BoxInterior (Q : Set G) (ρ : ℝ) : Prop :=
  ∀ {a h : ℝ}, 0 < a → 0 < h → h ≤ 1 → ∀ {y : G}, dist 1 y ≤ ρ * (a*h) →
    boxAction f U a⁻¹ h⁻¹ y ∈ Q

variable {f U}

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] [Fintype ι] in
theorem BoxInterior.mem (h : BoxInterior f U Q ρ) {y : G} (hy : dist 1 y ≤ ρ) : y ∈ Q := by
  have t := h (a := 1) (h := 1) zero_lt_one zero_lt_one le_rfl (y := y) (by simpa using hy)
  rwa [inv_one,boxAction,stretch_unit,U.id,MonoidHom.id_apply] at t

theorem Box.fits (q : Box f U Q) : ∃ ρ : ℝ, 0 < ρ ∧ BoxInterior f U Q ρ := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp q.nbhd
  obtain ⟨B,hB,lip⟩ := boxAction_lipschitz f U
  refine ⟨r/B,by positivity,?_⟩
  intro a h ha hh hh' y hy
  have g := lip (inv_pos.mpr ha) (one_le_inv₀ hh |>.mpr hh') 1 y
  rw [map_one] at g
  apply sub
  rw [mem_closedBall,dist_comm]
  exact g.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (by field_simp))

end QINilpotent.PaperI.Geometry
