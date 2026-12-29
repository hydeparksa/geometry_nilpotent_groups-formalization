module

public import QINilpotent.PaperI.BoxDomain.Increment

/-! Comparison with a larger box uses the same block diagonal linear map on the smaller one. -/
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

omit [FiniteDimensional ℝ V]

theorem boxAction_cancel (ha : 0 < a) (hh : 0 < h) (w : G) :
    boxAction f U a h (boxAction f U a⁻¹ h⁻¹ w) = w := by
  rw [boxAction_mul _ _ _ _ hh (inv_pos.mpr hh),mul_inv_cancel₀ ha.ne',mul_inv_cancel₀ hh.ne',
    boxAction,stretch_unit,U.id,MonoidHom.id_apply]

noncomputable def Family.slope (ω : Ω) (b : G) (r t : ℝ) :=
  fit f H.horizontal (M.box f U ω b r t)

theorem Family.slope_block (ω : Ω) (b : G) (r t : ℝ) :
    IsBlock f (M.slope f U ω b r t) := fit_block _ _ _

theorem Family.compare (ω : Ω) (b : G) (hr : 0 < r) (ht : 0 < t)
    (ha : 0 < a) (hh : 0 < h) (w : G) :
    M.box f U ω b r t w - M.slope f U ω b (r*a) (t*h) (H.horizontal.p w) =
      stretch f a h (M.error f U ω b (r*a) (t*h) (boxAction f U a⁻¹ h⁻¹ w)) := by
  have act := M.scale f U ω b hr ht ha hh (boxAction f U a⁻¹ h⁻¹ w)
  rw [boxAction_cancel f U ha hh] at act
  rw [act,Family.error,remainderMap,map_sub,boxAction_proj]
  congr 1
  exact ((M.slope_block f U ω b (r*a) (t*h)).stretch_apply a h _).trans
    (congrArg (M.slope f U ω b (r*a) (t*h)) (stretch_cancel f ha hh _)) |>.symm

end QINilpotent.PaperI.Geometry
