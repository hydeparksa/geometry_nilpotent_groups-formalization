module

public import QINilpotent.PaperI.BoxVariation.Normalisation

/-! A projection above the input weight is an ordinary rescaling multiplied by the ratio of side lengths and divided by the record error. -/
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
variable {r s : ℚ} {v : V}

omit [FiniteDimensional ℝ V]

theorem off_diagonal (x : G) (hv : v ∈ f.layer r) (hrs : r < s) :
    piece f s (z.u (x * H.horizontal.lift v) - z.u x) =
      (z.ε⁻¹ * z.t^((r:ℝ)-(s:ℝ))) • piece f s (clean f
        (M.ordinary D z.ω (z.shift x) (side z.r z.t r) (H.horizontal.lift v))) := by
  have hp : 0 < side z.r z.t r := mul_pos z.range.rpos (Real.rpow_pos_of_pos z.tpos _)
  have he : boxAction f U z.r z.t (H.horizontal.lift v) =
      D.δ (side z.r z.t r) (H.horizontal.lift v) := by
    rw [boxAction,U.lift,stretch_layer f hv]
    exact (H.scale hp v).symm
  have ratio : z.t^((r:ℝ)-(s:ℝ)) = side z.r z.t r * side z.r⁻¹ z.t⁻¹ s := by
    rw [← side_ratio z.tpos,side,side,side,side,one_mul,one_mul]
    have := z.range.rpos
    field_simp
  rw [z.increment,map_smul,map_sub,show H.horizontal.p (H.horizontal.lift v) = v
    from H.horizontal.proj v,piece_layer f s (z.block _ _ hv),ite_eq_right hrs.ne,sub_zero,
    M.box_eq f U _ _ z.range.rpos,piece_stretch,he,Family.ordinary,normalFirst,inv_inv,
    map_smul,map_smul,smul_smul,smul_smul,ratio]
  congr 1
  field_simp

end Record

end QINilpotent.PaperI.Geometry
