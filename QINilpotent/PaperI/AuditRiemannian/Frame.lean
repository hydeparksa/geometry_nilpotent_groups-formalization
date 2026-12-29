module

public import QINilpotent.PaperI.AuditMetric.Bilipschitz
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! A smooth Euclidean chart yields an orthonormal frame by translating its derivative from the identity. Left translations preserve the resulting velocity exactly. -/
@[expose] public section
namespace QINilpotent.PaperI.Riemann
open Module Set
open Filter Topology Scaling Bundle Manifold Metric
open scoped ContDiff Manifold RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    {I : ModelWithCorners ℝ E X}
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (D : Diffeomorph I 𝓘(ℝ,W) G W ∞)

noncomputable def based (x : G) : Diffeomorph I 𝓘(ℝ,W) G W ∞ :=
  ⟨(Equiv.mulLeft x⁻¹).trans D.toEquiv,
    D.contMDiff.comp (contMDiff_const.mul contMDiff_id),
    contMDiff_const.mul D.symm.contMDiff⟩

theorem based_apply (x y : G) : based D x y = D (x⁻¹*y) := rfl

theorem based_smooth :
    ContMDiff (I.prod I) 𝓘(ℝ,W) ∞ (fun z : G × G => based D z.1 z.2) :=
  D.contMDiff.comp (contMDiff_fst.inv.mul contMDiff_snd)

noncomputable def velocity (x : G) : TangentSpace I x ≃L[ℝ] W :=
  (((based D x).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).trans
    (NormedSpace.fromTangentSpace (based D x x))

theorem velocity_apply (x : G) (v : TangentSpace I x) :
    velocity D x v = NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ,W) (based D x) x v) := rfl

theorem velocity_left (a x : G) (v : TangentSpace I x) :
    velocity D (a*x) (mfderiv I I (fun y => a*y) x v) = velocity D x v := by
  have sm : ContMDiff I I ∞ (fun y => a*y) := contMDiff_const.mul contMDiff_id
  have eq : based D (a*x) ∘ (fun y => a*y) = based D x := by
    funext y
    simp [based_apply,mul_assoc]
  have h := mfderiv_comp x (((based D (a*x)).contMDiff.mdifferentiable (by simp)) (a*x))
    (sm.mdifferentiable (by simp) x)
  rw [eq] at h
  exact congrArg (fun u => NormedSpace.fromTangentSpace (based D x x) (u v)) h.symm

noncomputable def fields (a : G) : G → E →L[ℝ] W :=
  inTangentCoordinates I 𝓘(ℝ,W) id (fun x => based D x x)
    (fun x => mfderiv I 𝓘(ℝ,W) (based D x) x) a

theorem fields_smooth (a : G) : ContMDiffAt I 𝓘(ℝ,E →L[ℝ] W) ∞ (fields D a) a := by
  have : IsManifold I 1 G := IsManifold.of_le (n := ∞) (by simp)
  exact ContMDiffAt.mfderiv (fun x y => based D x y) id (based_smooth D (a,a))
    contMDiffAt_id (by simp)

end QINilpotent.PaperI.Riemann
