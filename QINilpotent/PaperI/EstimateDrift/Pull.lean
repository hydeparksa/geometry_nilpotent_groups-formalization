module

public import QINilpotent.PaperI.EstimateTime.Fixed
public import QINilpotent.PaperI.EstimateWeight.Free
public import QINilpotent.PaperI.FreeDrift.Theorem

/-! Triangular substitution for the heat operator. We pull back a single
heat kernel, leaving the random distribution in its original coordinates. -/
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

noncomputable def twisted (j : ι) := R.linear F (-z) (F.i (R.b j))

theorem fixed {j : ι} (h : j ≠ R.y) : twisted R F z j = F.i (R.b j) :=
  R.linear_fixed F _ h

theorem clock : twisted R F z R.y = F.i (R.b R.y) - R.correction F z := by
  rw [twisted,R.linear_y,map_neg,sub_eq_add_neg]

theorem law : PreservesLaw F.e (R.linear F z) := by
  intro x y
  apply F.e.exp.injective
  simp only [ExpChart.product,R.exp_linear,F.e.exp.apply_symm_apply,map_mul]

theorem cancel : R.linear F z ∘ twisted R F z = F.i ∘ R.b := by
  ext j
  exact (R.equiv F z).apply_symm_apply (F.i (R.b j))

noncomputable def pull : 𝓢(F.L, ℝ) →L[ℝ] 𝓢(F.L, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (R.equiv F z)

theorem pull_apply (f : 𝓢(F.L, ℝ)) (x : F.L) :
    pull R F z f x = f (R.linear F z x) := rfl

theorem pull_op (P : Operator ι) (f : 𝓢(F.L, ℝ)) :
    onS F.H.central (twisted R F z) P (pull R F z f) =
      pull R F z (onS F.H.central (F.i ∘ R.b) P f) := by
  ext x
  have eq (y : F.L) : pull R F z f y = 1 * f (R.linear F z y) := (one_mul _).symm
  rw [natural F.H.central (twisted R F z) (law R F z) P eq,cancel,one_mul,pull_apply]

end Drift
end Heat

end QINilpotent.PaperI.Estimates
