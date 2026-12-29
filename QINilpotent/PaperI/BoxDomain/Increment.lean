module

public import QINilpotent.PaperI.BoxDomain.Action

/-! The change of centre and side lengths for increments is exact before taking limits. -/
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

theorem Family.scale (ω : Ω) (b : G) (hr : 0 < r) (ht : 0 < t)
    (ha : 0 < a) (hh : 0 < h) (w : G) :
    M.box f U ω b r t (boxAction f U a h w) =
      stretch f a h (M.box f U ω b (r*a) (t*h) w) := by
  rw [M.box_eq f U ω b hr,M.box_eq f U ω b (mul_pos hr ha),boxAction_mul _ _ _ _ ht hh,
    ← LinearMap.comp_apply (stretch f a h),stretch_mul f _ _ hh (inv_pos.mpr (mul_pos ht hh)),
    mul_inv_rev,mul_inv_rev,mul_inv_cancel_left₀ ha.ne',mul_inv_cancel_left₀ hh.ne']

theorem Family.recentre (ω : Ω) (b : G) (hr : 0 < r) (t : ℝ) (x w : G) :
    M.box f U ω b r t (x*w) - M.box f U ω b r t x =
      M.box f U ω (b * boxAction f U r t x) r t w := by
  rw [M.box_eq f U ω b hr,M.box_eq f U ω b hr,M.box_eq f U ω _ hr,
    ← map_sub,← map_sub,move,move,sub_sub_sub_cancel_right,map_mul,← mul_assoc,move]

theorem Family.increment (ω : Ω) (b : G) (hr : 0 < r) (ht : 0 < t)
    (ha : 0 < a) (hh : 0 < h) (x w : G) :
    M.box f U ω b r t (x * boxAction f U a h w) - M.box f U ω b r t x =
      stretch f a h (M.box f U ω (b * boxAction f U r t x) (r*a) (t*h) w) := by
  rw [M.recentre _ _ _ _ hr,M.scale _ _ _ _ hr ht ha hh]

end QINilpotent.PaperI.Geometry
