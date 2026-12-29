module

public import QINilpotent.PaperI.AuditExamples.Model

/-! Paper I §20, the same smooth ergodic hull gives the pointwise bound, all shear limits, and full discrepancy with zero stable space. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set
open Filter Topology MeasureTheory Cuts Mark PaperII.Weak Scaling Hull Paths
open scoped RealInnerProductSpace ENNReal NNReal

open Heis Real
noncomputable local instance : MetricSpace H := Paths.metric e smooth
local instance : IsIsometricSMul H H := Paths.left e smooth

variable {w : ℝ → ℝ}
namespace Counterexample

variable (U : Counterexample w)

noncomputable def hull := U.L.family.hull U.L.joint_action

theorem regular : Model U.hull U.L.family.θ U.z U.q :=
  U.L.family.model U.L.joint_action U.L.identity U.full.2.1 U.z U.plain

theorem pointwise :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∀ g, dist 1 g ≤ r → ∀ ω,
      ‖U.hull.ordinaryError O.p g ω‖ ≤ B * min (w r) (√r) := by
  obtain ⟨B,hB,h⟩ := U.control
  refine ⟨B,hB,fun r hr g hg => ?_⟩
  change length e (1⁻¹*g) ≤ r at hg
  rw [inv_one,one_mul] at hg
  rw [hull,U.L.family.hull_error]
  exact h _ hr g hg

theorem growth : U.hull.Growth O.p w := by
  obtain ⟨B,_,h⟩ := U.L.metric U.control
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr g hg
  rw [hull,U.L.family.hull_error]
  exact h _ hr g hg

theorem stable {D : Type*} [AddCommGroup D] [Module ℝ D] :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (A : Piece ⊤ (Mark.second (⊤ : LieIdeal ℝ V)) D)
      (b : FirstMap e (avg U.L.family.θ) (⊤ : LieIdeal ℝ V)),
      residual U.hull.shift.koopman U.L.family.θ A C b ⊤ = ⊥ ∧
      Scaling.stable (residual U.hull.shift.koopman U.L.family.θ A C b) = ⊥ :=
  U.L.family.hull_stable U.L.joint_action U.L.identity (U.L.strict U.control)

theorem subsequential (r : V →ₗ[ℝ] ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a,
      Tendsto (fun n => U.hull.secondSeq O.p O.q O.γ U.z (φ n) a) atTop (𝓝 (r a))) ↔
      ∃ l, r = Threshold.Contact.shear l := by
  simp_rw [U.regular.second]
  constructor
  · rintro ⟨φ,hφ,h⟩
    have hz : r Z = 1 := tendsto_nhds_unique (h Z) (U.centre.comp hφ.tendsto_atTop)
    refine ⟨r.comp (LinearMap.inl ℝ Plane ℝ),LinearMap.ext fun v => ?_⟩
    have he : v = v.2 • Z + (v.1,0) := by ext <;> simp [Z]
    conv_lhs => rw [he,map_add,map_smul,hz,smul_eq_mul,mul_one]
    rfl
  · rintro ⟨l,rfl⟩
    obtain ⟨φ,hφ,k⟩ := U.full.1 l
    exact ⟨φ,hφ,Threshold.Contact.evaluate (q := U.q ∘ φ) k⟩

end Counterexample

end QINilpotent.PaperI.Examples.Pulse
