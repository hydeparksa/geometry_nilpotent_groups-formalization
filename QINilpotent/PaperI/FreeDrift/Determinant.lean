module

public import QINilpotent.PaperI.FreeDrift.Polynomial
public import QINilpotent.PaperII.Planes.Unit

/-! On every parameter line the determinant has a polynomial reciprocal.
It is therefore constant and equal to its value at the identity. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

namespace Drift
variable {V ι T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype T] {c : ℕ} (D : Drift V ι T) (F : Model V c) (z : T → ℝ)

theorem det_inv : (D.linear F z).det * (D.linear F (-z)).det = 1 := by
  have eq : (D.linear F z).toLinearMap.comp (D.linear F (-z)).toLinearMap =
      LinearMap.id := by
    ext x
    change D.linear F z (D.linear F (-z) x) = x
    rw [← D.linear_add,add_neg_cancel,D.linear_zero]
  change (D.linear F z).toLinearMap.det * (D.linear F (-z)).toLinearMap.det = 1
  rw [← LinearMap.det_comp,eq,LinearMap.det_id]

theorem det : (D.linear F z).det = 1 := by
  have line : PolynomialMap (fun t : ℝ => t • z) := PolynomialMap.identity.smul (.const _)
  have p := (D.polynomial F).detCLM
  have h := Planes.constant (p.comp line) (p.comp line.neg) (fun t => D.det_inv F (t • z)) 1
  simp only [one_smul,zero_smul] at h
  have eq : (D.linear F 0).toLinearMap = LinearMap.id := LinearMap.ext (D.linear_zero F)
  rw [h]
  change (D.linear F 0).toLinearMap.det = 1
  rw [eq,LinearMap.det_id]

end Drift

end QINilpotent.PaperI.Geometry.Free
