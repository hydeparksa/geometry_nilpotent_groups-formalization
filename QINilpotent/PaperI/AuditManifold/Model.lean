module

public import QINilpotent.PaperI.AuditManifold.Samples
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! A regular ergodic hull on the simply connected Heisenberg Lie group, including the measurements and the full least discrepancy ideal. -/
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

theorem lie_heisenberg : SimplyConnectedSpace H ∧ Group.IsNilpotent H := by
  let _ := contractible_chart e
  exact ⟨inferInstance,Cuts.nilpotent C⟩

structure RiemannianModel (A : RegularHull μ e e) (θ : V →ₗ[ℝ] Values V (Hilbert μ))
    (z : ℕ → Values Plane (Hilbert μ)) (q : ℕ → V →ₗ[ℝ] ℝ) : Prop where
  smooth : ∀ o, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (A.map o)
  uniform : UniformFrames e e A.map
  bilipschitz : ∃ K : ℝ≥0, ∀ o,
    LipschitzWith K (A.map o) ∧ AntilipschitzWith K (A.map o) ∧ Function.Surjective (A.map o)
  velocity : ∀ v, (fun o => A.jet o v) =ᵐ[μ] rep (θ v)
  first : A.firstMark O.p = O.p
  cuts : ∃ P, Standard A.shift.koopman P ∧ ScalarCuts e A.shift.koopman P ∧ A.Primitive P O.p z
  second : ∀ j v, A.secondSeq O.p O.q O.γ z j v = q j v
  no_primitive : ∀ (l : Dual ℝ Plane) (u : Hilbert μ),
    (∀ g, (fun o => l (A.ordinaryError O.p g o)) =ᵐ[μ] ⇑(A.shift.koopman.T g u - u)) → l = 0
  full : ∀ N : Submodule ℝ V, e.ideal N → (A.WeakAttained N ↔ N = ⊤)

namespace Family
variable {T : System μ} (P : Family T) (hj : Measurable (Function.uncurry T.shift))

theorem riemannian_model (id : P.Identity) (bad : Threshold.Contact.Different T.S P.θ)
    (z : ℕ → Values Plane (Hilbert μ))
    (hz : ∀ j, Plain e (T.cuts j) ((initial e T.S e P.θ).original O) (z j)) :
    RiemannianModel (P.riemannianHull hj) P.θ z ((initial e T.S e P.θ).qseq O z) := by
  have h := P.model hj id bad z hz
  obtain ⟨K,_,hk⟩ := P.common_bi
  exact ⟨P.manifold_smooth hj,P.manifold_uniform hj,⟨K,hk⟩,h.velocity,h.first,h.cuts,h.second,
    h.no_primitive,h.full⟩

end Family

end QINilpotent.PaperI.Examples.Heis
