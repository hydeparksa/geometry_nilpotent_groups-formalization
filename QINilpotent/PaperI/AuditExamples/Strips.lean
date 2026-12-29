module

public import QINilpotent.PaperI.AuditExamples.Model

/-! Paper I §19, standard and modified cuts on the identical regular hull. The standard coefficient has square-root order for a = 0 and a nonzero finite limit for a = 1/6. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set
open Filter Topology MeasureTheory Cuts Mark PaperII.Weak Scaling Hull Paths
open scoped RealInnerProductSpace ENNReal NNReal

open Heis Real
noncomputable local instance : MetricSpace H := Paths.metric e smooth
local instance : IsIsometricSMul H H := Paths.left e smooth
namespace Sample
variable {a : ℝ} (U : Sample a) (hj : Measurable (Function.uncurry U.P.T.shift))

noncomputable def hull := U.P.family.hull hj

theorem regular : Model (U.hull hj) U.P.family.θ U.z U.q :=
  U.P.family.model hj U.P.identity U.different U.z U.plain

theorem modified :
    ∃ P, ScalarCuts e (U.hull hj).shift.koopman P ∧ ∃ z, (U.hull hj).Primitive P O.p z ∧
      ∀ j v, (U.hull hj).secondSeq O.p O.q O.γ z j v = O.q v := by
  obtain ⟨J,c,z,hz,h⟩ := U.alternative
  exact ⟨_,U.P.family.hull_cuts hj c,z,U.P.family.hull_primitive hj hz,
    fun j v => (U.P.family.hull_second hj z j v).trans (congrArg (fun q => q v) (h j))⟩

theorem rate (U : Sample 0) (hj : Measurable (Function.uncurry U.P.T.shift)) :
    ∃ c B : ℝ, 0 < c ∧ c < B ∧ ∀ j : ℕ, 1 ≤ j →
      c * √(j:ℝ) ≤ -((U.hull hj).secondSeq O.p O.q O.γ U.z j X) ∧
      -((U.hull hj).secondSeq O.p O.q O.γ U.z j X) ≤ B * √(j:ℝ) ∧
      (U.hull hj).secondSeq O.p O.q O.γ U.z j Y = 0 ∧
      (U.hull hj).secondSeq O.p O.q O.γ U.z j Z = 1 := by
  obtain ⟨c,B,hc,hB,h⟩ := U.sqrt_rate
  simp_rw [(U.regular hj).second]
  exact ⟨c,B,hc,hB,fun j hj => ⟨(h j hj).1,(h j hj).2,U.qY j,U.qZ j⟩⟩

theorem strict_power (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ r : ℝ, 1 ≤ r →
      ∀ g, dist 1 g ≤ r → ∀ᵐ ω ∂U.P.L.μ, ‖(U.hull hj).ordinaryError O.p g ω‖ ≤ K*r^b := by
  obtain ⟨K,hK,b,hb,hb',h⟩ := U.strict ha
  refine ⟨K,hK,b,hb,hb',fun r hr g hg => ?_⟩
  change length e (1⁻¹*g) ≤ r at hg
  rw [inv_one,one_mul] at hg
  rw [hull,U.P.family.hull_error]
  exact h _ hr g hg

theorem stable (ha : 0 < a) {D : Type*} [AddCommGroup D] [Module ℝ D] :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (A : Piece ⊤ (Mark.second (⊤ : LieIdeal ℝ V)) D)
      (b : FirstMap e (avg U.P.family.θ) (⊤ : LieIdeal ℝ V)),
      residual (U.hull hj).shift.koopman U.P.family.θ A C b ⊤ = ⊥ ∧
      Scaling.stable (residual (U.hull hj).shift.koopman U.P.family.θ A C b) = ⊥ :=
  U.P.family.hull_stable hj U.P.identity (U.strict ha)

theorem limits (U : Sample (1/6)) (hj : Measurable (Function.uncurry U.P.T.shift)) :
    Tendsto (fun j => (U.hull hj).secondSeq O.p O.q O.γ U.z j X) atTop (𝓝 (-U.c)) ∧
    -U.c < 0 ∧
    ∃ P, ScalarCuts e (U.hull hj).shift.koopman P ∧ ∃ z, (U.hull hj).Primitive P O.p z ∧
      ∀ j, (U.hull hj).secondSeq O.p O.q O.γ z j X = 0 := by
  obtain ⟨P,hP,z,hz,h⟩ := U.modified hj
  refine ⟨?_,neg_neg_of_pos U.positive,P,hP,z,hz,fun j => h j X⟩
  simp_rw [(U.regular hj).second]
  exact U.endpoint

end Sample

end QINilpotent.PaperI.Examples.Strips
