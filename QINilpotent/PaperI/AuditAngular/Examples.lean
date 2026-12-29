module

public import QINilpotent.PaperI.AuditManifold.Strips
public import QINilpotent.PaperI.AuditAngular.Pointwise
public import QINilpotent.PaperI.AuditChoice.Scalar

/-! The exact two cut sequences and all-sample estimates for the strip examples of Paper I §19. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set
open Filter Topology MeasureTheory Cuts Mark PaperII.Weak Scaling Hull Paths
open Bundle Manifold
open scoped RealInnerProductSpace NNReal Manifold ContDiff

open Heis Real
noncomputable local instance : MetricSpace H := Riemann.riemannianMetric e Heis.smooth
local instance : IsIsometricSMul H H := Riemann.isometric e Heis.smooth
noncomputable local instance : ChartedSpace V H := Riemann.atlas e
local instance : LieGroup 𝓘(ℝ,V) ∞ H := Riemann.lie e Heis.smooth
noncomputable local instance : RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,V) x) :=
  Riemann.riemannianBundle e Heis.smooth

namespace Sample
variable {a : ℝ} (U : Sample a) (hj : Measurable (Function.uncurry U.P.T.shift))

theorem holder : ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → ∀ g, dist 1 g ≤ r → ∀ o,
    ‖(U.riem hj).ordinaryError O.p g o‖ ≤ K*r^(1-a) := by
  obtain ⟨B,h⟩ := Riemann.compare e smooth
  have hp := zero_lt_one.trans_le h.unit
  obtain ⟨K,hK,k⟩ := U.times.pointwise
  refine ⟨K*B^(1-a),by positivity,fun r hr g hg o => ?_⟩
  have he : length e g ≤ B * r := by
    simpa only [inv_one,one_mul] using
      (h.lower 1 g).trans (mul_le_mul_of_nonneg_left hg hp.le)
  rw [riem,U.P.family.manifold_error,mul_assoc,← Real.mul_rpow hp.le hr.le]
  exact k _ (mul_pos hp hr) g he o

theorem standard_cuts :
    let P := fun j => (U.P.L.standard j).P
    Standard (U.riem hj).shift.koopman P ∧ ScalarCuts e (U.riem hj).shift.koopman P ∧
      Monotone (fun j => (P j).toLinearMap.range) ∧ (U.riem hj).Primitive P O.p U.z := by
  refine ⟨?_,U.P.family.hull_cuts hj U.P.L.common,?_,U.P.family.hull_primitive hj U.plain⟩
  · rw [riem,U.P.family.manifold_action]
    exact ⟨U.P.L.strong,rfl⟩
  simp only [Choices.projection_range]
  exact Angular.monotone U.P.L.flag U.P.L.strong

theorem modified_cuts :
    let P := fun j => (clipped U.P.L j).P
    ScalarCuts e (U.riem hj).shift.koopman P ∧
      Monotone (fun j => (P j).toLinearMap.range) ∧
      (∀ j, (P j).toLinearMap.range ≤ (U.P.L.standard j).P.toLinearMap.range) ∧
    ∃ z, (U.riem hj).Primitive P O.p z ∧
      ∀ j v, (U.riem hj).secondSeq O.p O.q O.γ z j v = O.q v := by
  obtain ⟨z,hz,_⟩ := U.P.primitives (clipped_common U.P.L)
  refine ⟨U.P.family.hull_cuts hj (clipped_common U.P.L),?_,?_,z,
    U.P.family.hull_primitive hj hz,fun j v => ?_⟩
  · simp only [Choices.projection_range]
    exact clipped_mono U.P.L
  · simp only [Choices.projection_range]
    exact clipped_sub U.P.L
  exact (U.P.family.hull_second hj z j v).trans
    (congrArg (fun q => q v) (U.P.clipped_mark j (z j) (hz j)))

end Sample

universe u

theorem strip_hulls {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/6) :
    ∃ (U : Sample a) (hj : Measurable (Function.uncurry U.P.T.shift)),
      let A := U.riem hj
      let S := fun j => (U.P.L.standard j).P
      let P := fun j => (clipped U.P.L j).P
      RiemannianModel A U.P.family.θ U.z U.q ∧
      (0 < a → Vanishing.{u} A U.P.family.θ) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → ∀ g, dist 1 g ≤ r → ∀ o,
        ‖A.ordinaryError O.p g o‖ ≤ K*r^(1-a)) ∧
      Standard A.shift.koopman S ∧ ScalarCuts e A.shift.koopman S ∧
        Monotone (fun j => (S j).toLinearMap.range) ∧ A.Primitive S O.p U.z ∧
      ScalarCuts e A.shift.koopman P ∧ Monotone (fun j => (P j).toLinearMap.range) ∧
      (∀ j, (P j).toLinearMap.range ≤ (S j).toLinearMap.range) ∧
      (∃ z, A.Primitive P O.p z ∧ ∀ j v, A.secondSeq O.p O.q O.γ z j v = O.q v) ∧
      (a < 1/6 → Tendsto (fun j => U.q j X) atTop atBot) ∧
      (a = 1/6 → Tendsto (fun j => (U.q j).toContinuousLinearMap) atTop
        (𝓝 (Threshold.Contact.shear ((-U.c) • π₁)).toContinuousLinearMap)) := by
  obtain ⟨U,hj⟩ := joint_sample ha hb
  obtain ⟨s,hS,m,q⟩ := U.standard_cuts hj
  obtain ⟨hP,i,l,z⟩ := U.modified_cuts hj
  refine ⟨U,hj,U.manifold_model hj,U.manifold_stable hj,U.holder hj,s,hS,m,q,hP,i,l,z,
    U.divergence,?_⟩
  rintro rfl
  exact U.limit

end QINilpotent.PaperI.Examples.Strips
