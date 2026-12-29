module

public import QINilpotent.PaperI.BoxBalls.Interior

/-! Recentring the divided displacement changes only the subtracted constant. -/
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
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
namespace Record
variable (z : Record f M U Q κ σ C n)
variable {a h ρ E : ℝ}

omit [FiniteDimensional ℝ V]

noncomputable def shift (x : G) := z.b * boxAction f U z.r z.t x

theorem shift_one : z.shift 1 = z.b := by rw [shift,map_one,mul_one]

theorem u_one : z.u 1 = 0 := by
  rw [u,X,M.box_eq f U _ _ z.range.rpos,Family.move,map_one,mul_one,sub_self,
    map_zero,map_zero,H.horizontal.one,map_zero,sub_zero,smul_zero]

theorem increment (x y : G) :
    z.u (x*y) - z.u x =
      z.ε⁻¹ • (M.box f U z.ω (z.shift x) z.r z.t y - z.A (H.horizontal.p y)) := by
  rw [u,u,H.horizontal.add,map_add,← smul_sub,X,shift,← M.recentre f U _ _ z.range.rpos]
  congr 1
  abel

theorem change_scale (ha : 0 < a) (hh : 0 < h) (x y : G) :
    z.u (x*y) - z.u x -
      (z.ε⁻¹ • (M.slope f U z.ω (z.shift x) (z.r*a) (z.t*h) - z.A)) (H.horizontal.p y) =
      z.ε⁻¹ • stretch f a h (M.error f U z.ω (z.shift x) (z.r*a) (z.t*h)
        (boxAction f U a⁻¹ h⁻¹ y)) := by
  rw [increment,LinearMap.smul_apply,LinearMap.sub_apply,← smul_sub,
    sub_sub_sub_cancel_right,M.compare f U _ _ z.range.rpos z.tpos ha hh]

end Record

end QINilpotent.PaperI.Geometry
