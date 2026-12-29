module

public import QINilpotent.PaperI.EstimateDrift.Inversion

/-! Change of the formal adjoint of the heat row under the drift
substitution. The drift is subtracted in the weak equation. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
open Operator Scaling Geometry.Free
namespace Drift
variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] {c : ℕ} (R : Geometry.Free.Drift V ι κ)
    (F : Geometry.Free.Model V c) (z : κ → ℝ)
    (T : Letters ι) (ty : T.clock = some R.y)

noncomputable def generator (F : Geometry.Free.Model V c) :
    F.L →ₗ[ℝ] (𝓢(F.L, ℝ) →L[ℝ] 𝓢(F.L, ℝ)) where
  toFun := leftS F.H.central
  map_add' x y := ContinuousLinearMap.ext fun f => leftS_add F.H.central x y f
  map_smul' t x := ContinuousLinearMap.ext fun f => leftS_smul F.H.central x t f

noncomputable def pair (k : κ) :=
  F.e.ad (F.i (R.b (R.i k))) (F.i (R.b (R.j k)))

theorem correction :
    leftS F.H.central (R.correction F z) =
      ∑ k, z k • leftS F.H.central (pair R F k) := by
  change generator F (R.correction F z) = _
  rw [R.correction_apply,_root_.map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

include ty

theorem laplace_same :
    onS F.H.central (twisted R F z) (adj T.laplace) =
      onS F.H.central (F.i ∘ R.b) (adj T.laplace) := by
  rw [Letters.laplace,_root_.map_sum,_root_.map_sum,_root_.map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j ≠ R.y := by rintro rfl; exact T.distinct ty hj
  rw [adj_pow,adj_letter,map_pow,map_pow,map_neg,map_neg,onS_letter,onS_letter,fixed _ _ _ h]
  rfl

theorem row :
    onS F.H.central (twisted R F z) (adj T.heat) =
      onS F.H.central (F.i ∘ R.b) (adj T.heat) +
        ∑ k, z k • leftS F.H.central (pair R F k) := by
  have eq : leftS F.H.central (twisted R F z R.y) =
      leftS F.H.central (F.i (R.b R.y)) - leftS F.H.central (R.correction F z) := by
    rw [clock]
    exact map_sub (generator F) _ _
  rw [Letters.heat,ty,Letters.temporalOp,map_add,adj_letter,map_add,map_add,
    map_neg,map_neg,onS_letter,onS_letter,laplace_same R F z T ty,eq,correction]
  simp only [Function.comp_apply]
  abel

theorem raw_row (w : 𝓢(F.L, ℝ) →L[ℝ] ℝ) (f : 𝓢(F.L, ℝ)) :
    w (onS F.H.central (twisted R F z) (adj T.heat) f) =
      w (onS F.H.central (F.i ∘ R.b) (adj T.heat) f) +
        ∑ k, z k * w (leftS F.H.central (pair R F k) f) := by
  rw [row R F z T ty,add_apply,map_add,sum_apply,_root_.map_sum]
  simp only [smul_apply,map_smul,smul_eq_mul]

end Drift
end Heat

end QINilpotent.PaperI.Estimates
