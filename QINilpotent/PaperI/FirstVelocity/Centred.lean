module

public import QINilpotent.PaperI.FirstVelocity.Source

/-! The first-layer error is the integral of the centred scalar field. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}

namespace Cocycle
variable (F : Cocycle μ G d)
variable {F} [IsProbabilityMeasure μ]
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    (v : F.Velocity e θ) (r : F.Acts S)
    (strong : S.Strong)

noncomputable def errorForm (Q : Split D) (θ : L →ₗ[ℝ] Values M (Hilbert μ)) (u : Dual ℝ M) :=
  (fluct.comp θ).flip (u.comp (Q.pr 0))

noncomputable def marking (Q : Split D) (θ : L →ₗ[ℝ] Values M (Hilbert μ)) :=
  (Q.pr 0).comp ((mean μ).comp θ)

omit [TopologicalSpace G] in
theorem errorForm_apply (θ : L →ₗ[ℝ] Values M (Hilbert μ)) (u : Dual ℝ M) (a : L) :
    errorForm Q θ u a = θ a (u.comp (Q.pr 0)) - u (marking Q θ a) • ones μ := rfl

include v

theorem Velocity.error_all (u : Dual ℝ M) (a : L) : All (errorForm Q θ u a) := by
  rw [errorForm_apply]
  apply (v.all a _).sub
  have he := ones_real (μ := μ) (marking Q θ a) u
  rw [simple_apply] at he
  exact (HasMoments.const _).congr he.symm

include r strong

theorem Velocity.error_integral (u : Dual ℝ M) (g : G) :
    Scalar.integral e S (errorForm Q θ u) g =
      F.row (u.comp (Q.pr 0)) g - u (marking Q θ (e.exp.symm g)) • ones μ := by
  let l := u.comp (Q.pr 0)
  let a := e.exp.symm g
  let c := u (marking Q θ a) • ones μ
  have he (t : ℝ) : Scalar.segment e S (errorForm Q θ u) a t =
      Scalar.segment e S (θ.flip l) a t - c := by
    rw [Scalar.segment,errorForm_apply,map_sub,map_smul (S.T _),r.fixed]
    rfl
  rw [v.integral Q r strong]
  change (∫ t : ℝ in 0..1, Scalar.segment e S (errorForm Q θ u) a t) =
    (∫ t : ℝ in 0..1, Scalar.segment e S (θ.flip l) a t) - c
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((Scalar.segment_cont strong _).intervalIntegrable _ _)
    (intervalIntegrable_const),intervalIntegral.integral_const,sub_zero,one_smul]

theorem Velocity.integrated (u : Dual ℝ M) (g : G) :
    F.defect Q e (marking Q θ) u g =ᵐ[μ] ⇑(Scalar.integral e S (errorForm Q θ u) g) := by
  rw [v.error_integral Q r strong]
  let l := u.comp (Q.pr 0)
  have he := ones_real (μ := μ) (marking Q θ (e.exp.symm g)) u
  rw [simple_apply] at he
  exact (Lp.coeFn_sub _ _ |>.trans ((F.row_ae l g).sub he)).symm

end Cocycle

end QINilpotent.PaperI.Scaling
