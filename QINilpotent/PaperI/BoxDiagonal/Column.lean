module

public import QINilpotent.PaperI.BoxDiagonal.Radius

/-! The matching projection at a generator is an ordinary rescaling at its own side length. -/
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
variable [Fintype ι]
namespace Record
variable (z : Record f M U Q κ σ C n)

omit [FiniteDimensional ℝ V]

omit [Fintype ι]

theorem matching_value {s : ℚ} {x : V} (hx : x ∈ f.layer s) :
    piece f s (z.X (H.horizontal.lift x)) = piece f s (clean f
      (M.ordinary D z.ω z.b (side z.r z.t s) (H.horizontal.lift x))) := by
  have hp : 0 < side z.r z.t s := mul_pos z.range.rpos (Real.rpow_pos_of_pos z.tpos _)
  have he : boxAction f U z.r z.t (H.horizontal.lift x) =
      D.δ (side z.r z.t s) (H.horizontal.lift x) := by
    rw [boxAction,U.lift,stretch_layer f hx]
    exact (H.scale hp x).symm
  rw [X,M.box_eq f U _ _ z.range.rpos,piece_stretch,side_inv z.tpos,he,
    Family.ordinary,normalFirst,inv_inv,map_smul,map_smul]

theorem column (j : ι) :
    z.A (f.e j) = piece f (f.w j) (clean f
      (M.ordinary D z.ω z.b (side z.r z.t (f.w j)) (H.horizontal.lift (f.e j)))) := by
  rw [A,Family.slope,fit,interpolate_eval]
  exact z.matching_value (f.in_layer rfl)

end Record

end QINilpotent.PaperI.Geometry
