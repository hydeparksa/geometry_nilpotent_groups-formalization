module

public import QINilpotent.PaperI.FreeModel.Generation
public import QINilpotent.PaperI.HorizontalMetric.Stratified

/-! Scalar substitutions are dilations. This supplies all the data
for the polygonal metric and the corresponding stratification. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}

namespace Generator
variable (F : Generator e i c)

noncomputable def scale (r : ℝ) : G →* G :=
  F.hom F.central le_rfl (r • i)

theorem scale_lift (r : ℝ) (v : V) :
    F.scale r (e.exp (i v)) = e.exp (i (r • v)) := by
  rw [scale,F.hom_lift,LinearMap.smul_apply,map_smul i]

theorem cancel {r s : ℝ} (h : r*s = 1) (x : G) : F.scale r (F.scale s x) = x := by
  have eq : (F.scale r).comp (F.scale s) = MonoidHom.id G := by
    refine F.ext fun v => ?_
    rw [MonoidHom.comp_apply,F.scale_lift,F.scale_lift,smul_smul,h,one_smul]
    rfl
  exact DFunLike.congr_fun eq x

noncomputable def dilation (r : ℝ) (hr : 0 < r) : G ≃* G where
  toFun := F.scale r
  invFun := F.scale r⁻¹
  left_inv := F.cancel (inv_mul_cancel₀ hr.ne')
  right_inv := F.cancel (mul_inv_cancel₀ hr.ne')
  map_mul' := map_mul _

noncomputable def presentation [FiniteDimensional ℝ V] (hc : 0 < c) : Presentation e i c where
  central := F.central
  injective := F.injective hc
  generate := F.generate
  δ r := if hr : 0 < r then F.dilation r hr else MulEquiv.refl G
  scale := by
    intro r hr
    rw [dite_eq_left hr]
    exact F.scale_lift r
  continuous := by
    intro r hr
    rw [dite_eq_left hr]
    exact F.cont F.central le_rfl (r⁻¹ • i)

end Generator

end QINilpotent.PaperI.Geometry.Free
