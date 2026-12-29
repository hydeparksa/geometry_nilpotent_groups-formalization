module

public import QINilpotent.PaperI.AuditManifold.Model

/-! Paper I §20, the counterexample for each divergent envelope with the same Riemannian distance on the domain and codomain. One sequence of standard angular cuts gives exactly all shear limits. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set
open Filter Topology MeasureTheory Cuts Mark PaperII.Weak Scaling Hull Paths
open Bundle Manifold
open scoped RealInnerProductSpace NNReal Manifold ContDiff

noncomputable local instance : MetricSpace H := Riemann.riemannianMetric e Heis.smooth
local instance : IsIsometricSMul H H := Riemann.isometric e Heis.smooth
noncomputable local instance : ChartedSpace V H := Riemann.atlas e
local instance : LieGroup 𝓘(ℝ,V) ∞ H := Riemann.lie e Heis.smooth
noncomputable local instance : RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,V) x) :=
  Riemann.riemannianBundle e Heis.smooth
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open Real

universe u

def Vanishing (A : RegularHull μ e e) (θ : V →ₗ[ℝ] Values V (Hilbert μ)) :=
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  ∀ (U : Type u) [AddCommGroup U] [Module ℝ U]
    (D : Piece ⊤ (Mark.second (⊤ : LieIdeal ℝ V)) U)
    (b : FirstMap e (avg θ) (⊤ : LieIdeal ℝ V)),
    residual A.shift.koopman θ D C b ⊤ = ⊥ ∧ stable (residual A.shift.koopman θ D C b) = ⊥

theorem sharp_example {w : ℝ → ℝ} (hw : Threshold.Envelope w)
    (div : ¬Threshold.IntegrableGrowth w) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : RegularHull μ e e) (θ : V →ₗ[ℝ] Values V (Hilbert μ))
      (z : ℕ → Values Plane (Hilbert μ)) (q : ℕ → V →ₗ[ℝ] ℝ),
      RiemannianModel A θ z q ∧ Vanishing.{u} A θ ∧
      (∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∀ g, dist 1 g ≤ r → ∀ o,
        ‖A.ordinaryError O.p g o‖ ≤ B * min (w r) (√r)) ∧
      ∀ p : V →ₗ[ℝ] ℝ, (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => (q (φ n)).toContinuousLinearMap) atTop (𝓝 p.toContinuousLinearMap)) ↔
        ∃ l, p = Threshold.Contact.shear l := by
  obtain ⟨U⟩ := Pulse.counterexample hw div
  refine ⟨_,_,U.L.μ,_,U.L.family.riemannianHull U.L.joint_action,U.L.family.θ,U.z,U.q,
    U.L.family.riemannian_model U.L.joint_action U.L.identity U.full.2.1 U.z U.plain,?_,?_,U.limits⟩
  · intro D _ _
    exact U.stable (D := D)
  obtain ⟨K,k⟩ := Riemann.compare e smooth
  have hK := k.unit
  obtain ⟨B,hB,h⟩ := U.control
  have hp := zero_lt_one.trans_le hK
  refine ⟨B*K,mul_pos hB hp,fun r hr g hg o => ?_⟩
  have he : length e g ≤ K * r := by
    simpa only [inv_one,one_mul] using
      (k.lower 1 g).trans (mul_le_mul_of_nonneg_left hg hp.le)
  rw [U.L.family.manifold_error,mul_assoc]
  refine (h _ (one_le_mul_of_one_le_of_one_le hK hr) g he o).trans ?_
  rw [mul_min_of_nonneg _ _ hp.le]
  exact mul_le_mul_of_nonneg_left
    (min_le_min (hw.scale hr hK) (Pulse.sqrt_envelope.scale hr hK)) hB.le

end QINilpotent.PaperI.Examples.Heis
