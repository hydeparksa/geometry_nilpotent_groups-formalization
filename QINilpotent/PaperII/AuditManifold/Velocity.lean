module

public import QINilpotent.PaperII.AuditManifold.Horizontal

/-! The velocity equation for a horizontal curve in the group is precisely its first-order equation in exponential coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E M V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra I G} {W : ℕ → Submodule ℝ (GroupLieAlgebra I G)} {c : ℕ}
    [LieGroup I ∞ G] (e : ExpChart G E)
    (a : ContMDiff 𝓘(ℝ,E) I ∞ e.exp) (b : ContMDiff I 𝓘(ℝ,E) ∞ e.exp.symm)
include a b

theorem log_field (g : G) (z : GroupLieAlgebra I G) :
    mfderiv I 𝓘(ℝ,E) e.exp.symm g (mulInvariantVectorField z g) =
      e.psi (e.exp.symm g) (e.tangent a b z) := by
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  rw [e.exp.symm_apply_apply]
  have eq := e.push_field a b x (e.tangent a b z)
  rw [LinearEquiv.symm_apply_apply] at eq
  exact eq

theorem log_velocity (γ : ℝ → G) (z : GroupLieAlgebra I G) (t : ℝ)
    (d : MDifferentiableAt 𝓘(ℝ,ℝ) I γ t) :
    deriv (e.exp.symm ∘ γ) t = e.psi (e.exp.symm (γ t)) (e.tangent a b z) ↔
      mfderiv 𝓘(ℝ,ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1) =
        mulInvariantVectorField z (γ t) := by
  have q := mfderiv_comp t (b.mdifferentiable (by simp) (γ t)) d
  rw [mfderiv_eq_fderiv] at q
  have r : fderiv ℝ (e.exp.symm ∘ γ) t 1 = mfderiv I 𝓘(ℝ,E) e.exp.symm (γ t)
      (mfderiv 𝓘(ℝ,ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1)) :=
    DFunLike.congr_fun q ((NormedSpace.fromTangentSpace t).symm 1)
  have f : Function.LeftInverse (mfderiv 𝓘(ℝ,E) I e.exp (e.exp.symm (γ t)))
      (mfderiv I 𝓘(ℝ,E) e.exp.symm (γ t)) :=
    fun u => DFunLike.congr_fun (e.derivative_right a b (γ t)) u
  rw [← fderiv_apply_one_eq_deriv,r,← log_field e a b]
  exact f.injective.eq_iff

theorem arc_velocity (γ : ℝ → G) (z : GroupLieAlgebra I G) (t : ℝ) :
    HasDerivAt (e.exp.symm ∘ γ) (e.psi (e.exp.symm (γ t)) (e.tangent a b z)) t ↔
      MDifferentiableAt 𝓘(ℝ,ℝ) I γ t ∧
        mfderiv 𝓘(ℝ,ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1) =
          mulInvariantVectorField z (γ t) := by
  constructor
  · intro l
    have d := (a.mdifferentiable (by simp) (e.exp.symm (γ t))).comp t
      (mdifferentiableAt_iff_differentiableAt.mpr l.differentiableAt)
    rw [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at d
    exact ⟨d,(log_velocity e a b γ z t d).mp l.deriv⟩
  · rintro ⟨d,l⟩
    rw [← (log_velocity e a b γ z t d).mpr l]
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((b.mdifferentiable (by simp) (γ t)).comp t d)).hasDerivAt

end QINilpotent.PaperII.Audit
