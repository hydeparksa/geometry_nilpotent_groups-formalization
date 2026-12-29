module

public import QINilpotent.PaperI.AuditManifold.Threshold

/-! Paper I §19 on smooth Riemannian Heisenberg hulls. All values survive with one standard flag and one modified sequence, for every exponent in the strip family. -/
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

noncomputable def riem := U.P.family.riemannianHull hj

theorem manifold_model : RiemannianModel (U.riem hj) U.P.family.θ U.z U.q :=
  U.P.family.riemannian_model hj U.P.identity U.different U.z U.plain

theorem manifold_modified :
    ∃ P, ScalarCuts e (U.riem hj).shift.koopman P ∧ ∃ z, (U.riem hj).Primitive P O.p z ∧
      ∀ j v, (U.riem hj).secondSeq O.p O.q O.γ z j v = O.q v :=
  U.modified hj

theorem manifold_strict (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ r : ℝ, 1 ≤ r →
      ∀ g, dist 1 g ≤ r → ∀ᵐ o ∂U.P.L.μ, ‖(U.riem hj).ordinaryError O.p g o‖ ≤ K*r^b := by
  obtain ⟨B,h⟩ := Riemann.compare e smooth
  have hp := zero_lt_one.trans_le h.unit
  obtain ⟨K,hK,b,hb,hb',k⟩ := U.strict ha
  refine ⟨K*B^b,by positivity,b,hb,hb',fun r hr g hg => ?_⟩
  have he : length e g ≤ B * r := by
    simpa only [inv_one,one_mul] using
      (h.lower 1 g).trans (mul_le_mul_of_nonneg_left hg hp.le)
  rw [riem,U.P.family.manifold_error,mul_assoc,← Real.mul_rpow hp.le (zero_le_one.trans hr)]
  exact k _ (one_le_mul_of_one_le_of_one_le h.unit hr) g he

universe u

theorem manifold_stable (ha : 0 < a) : Vanishing.{u} (U.riem hj) U.P.family.θ := by
  intro D _ _
  exact U.stable hj ha (D := D)

theorem manifold_limits (U : Sample (1/6)) (hj : Measurable (Function.uncurry U.P.T.shift)) :
    Tendsto (fun j => (U.riem hj).secondSeq O.p O.q O.γ U.z j X) atTop (𝓝 (-U.c)) ∧
    -U.c < 0 ∧
    ∃ P, ScalarCuts e (U.riem hj).shift.koopman P ∧ ∃ z, (U.riem hj).Primitive P O.p z ∧
      ∀ j, (U.riem hj).secondSeq O.p O.q O.γ z j X = 0 := U.limits hj

theorem manifold_rate (U : Sample 0) (hj : Measurable (Function.uncurry U.P.T.shift)) :
    ∃ c B : ℝ, 0 < c ∧ c < B ∧ ∀ j : ℕ, 1 ≤ j →
      c * √(j:ℝ) ≤ -((U.riem hj).secondSeq O.p O.q O.γ U.z j X) ∧
      -((U.riem hj).secondSeq O.p O.q O.γ U.z j X) ≤ B * √(j:ℝ) ∧
      (U.riem hj).secondSeq O.p O.q O.γ U.z j Y = 0 ∧
      (U.riem hj).secondSeq O.p O.q O.γ U.z j Z = 1 := U.rate hj

end Sample

end QINilpotent.PaperI.Examples.Strips
