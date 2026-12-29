module

public import QINilpotent.PaperI.ExampleContact.Equiv

/-! After dilation by R the left differential has the form I+tA. Its only remaining dependence on 1/R is linear. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal
open Paths
namespace Recipe
variable (D : Recipe) {t : ℝ} {p : Plane}
variable {a : ℝ → Heis.H} {s : ℝ} {v : V}

noncomputable def axis : V →L[ℝ] Plane := ContinuousLinearMap.fst _ _ _
noncomputable def centre : V →L[ℝ] ℝ := ContinuousLinearMap.snd _ _ _
noncomputable def firstCoord : V →L[ℝ] ℝ := (ContinuousLinearMap.fst _ _ _).comp axis
noncomputable def secondCoord : V →L[ℝ] ℝ := (ContinuousLinearMap.snd _ _ _).comp axis

noncomputable def ray (z : ℝ) (p : Plane) : V →L[ℝ] Plane :=
  ((D.β*z) • centre - D.b p.2 • firstCoord).prod secondCoord

noncomputable def response (t z : ℝ) (p : Plane) : V →L[ℝ] V :=
  ((fderiv ℝ (D.field t) p).comp (D.ray z p)).prod
    ((D.β*D.U (D.location t p)) • centre)

theorem ray_apply (z : ℝ) (p : Plane) (v : V) :
    D.ray z p v = (D.β*z*v.2-D.b p.2*v.1.1,v.1.2) := rfl

theorem response_apply (t z : ℝ) (p : Plane) (v : V) :
    D.response t z p v = (fderiv ℝ (D.field t) p (D.ray z p v),D.β * D.U (D.location t p) * v.2) :=
  rfl

theorem scale_frame (ht : |t| < D.δ) (p : Plane) (R : ℝ) (hR : 0 < R) (v : V) :
    Heis.δ R (D.frame t p (Heis.δ R⁻¹ v)) = v + t • D.response t R⁻¹ p v := by
  have hd : D.direction p (Heis.δ R⁻¹ v) = R⁻¹ • D.ray R⁻¹ p v := by
    ext <;> simp [direction,Heis.δ,ray_apply]
    ring
  have hm : fderiv ℝ (D.move t) p = t • fderiv ℝ (D.field t) p :=
    (((D.packet.slice ht).smooth.differentiable (by simp) p).hasFDerivAt.const_smul t).fderiv
  rw [frame,hd,hm,D.response_apply,map_smul]
  ext <;> simp [Heis.δ] <;> field_simp

end Recipe

end QINilpotent.PaperI.Examples.Contact
