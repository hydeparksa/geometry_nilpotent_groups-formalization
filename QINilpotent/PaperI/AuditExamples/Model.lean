module

public import QINilpotent.PaperI.AuditExamples.Marks
public import QINilpotent.PaperI.AuditThreshold.Positive

/-! The sampled Heisenberg examples use the standard Z,X,Y flag, a single probability space, and the original action and velocity. Full discrepancy holds even for the weak formulation of gauge change. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set
open Filter Topology MeasureTheory Cuts Mark PaperII.Weak Scaling Hull Paths
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable local instance : MetricSpace H := Paths.metric e smooth
local instance : IsIsometricSMul H H := Paths.left e smooth
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Standard (S : Action H (Hilbert μ)) (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ) :=
  ∃ h : S.Strong,
    P = fun j => ((Threshold.Heis.flag e S X Y Z central
      (fun g k => ⟨_,commutator g k⟩) spans).cuts h j).P

structure Model (A : RegularHull μ e e) (θ : V →ₗ[ℝ] Values V (Hilbert μ))
    (z : ℕ → Values Plane (Hilbert μ)) (q : ℕ → V →ₗ[ℝ] ℝ) : Prop where
  smooth : ∀ ω, SmoothSample e e (A.map ω)
  uniform : UniformFrames e e A.map
  bilipschitz : ∃ K : ℝ≥0, ∀ ω,
    LipschitzWith K (A.map ω) ∧ AntilipschitzWith K (A.map ω) ∧ Function.Surjective (A.map ω)
  velocity : ∀ v, (fun ω => A.jet ω v) =ᵐ[μ] rep (θ v)
  first : A.firstMark O.p = O.p
  cuts : ∃ P, Standard A.shift.koopman P ∧ ScalarCuts e A.shift.koopman P ∧ A.Primitive P O.p z
  second : ∀ j v, A.secondSeq O.p O.q O.γ z j v = q j v
  no_primitive : ∀ (l : Dual ℝ Plane) (u : Hilbert μ),
    (∀ g, (fun ω => l (A.ordinaryError O.p g ω)) =ᵐ[μ] ⇑(A.shift.koopman.T g u - u)) → l = 0
  full : ∀ N : Submodule ℝ V, e.ideal N → (A.WeakAttained N ↔ N = ⊤)

namespace Family
variable {T : System μ} (P : Family T) (hj : Measurable (Function.uncurry T.shift))

theorem hull_error (g : H) :
    (P.hull hj).ordinaryError O.p g = Threshold.error O e P.F P.θ g := by
  funext ω
  rw [RegularHull.ordinaryError,(P.hull hj).firstMark_eq (P.hull_rep hj)]
  rfl

theorem model (id : P.Identity) (bad : Threshold.Contact.Different T.S P.θ)
    (z : ℕ → Values Plane (Hilbert μ))
    (hz : ∀ j, Plain e (T.cuts j) ((initial e T.S e P.θ).original O) (z j)) :
    Model (P.hull hj) P.θ z ((initial e T.S e P.θ).qseq O z) := by
  have mk := P.marked id
  refine ⟨P.hull_smooth hj,P.hull_uniform hj,⟨_,P.hull_bilipschitz hj⟩,P.hull_rep hj,
    P.hull_first hj id,?_,P.hull_second hj z,?_,P.hull_least hj (Threshold.Contact.least mk bad)⟩
  · refine ⟨_,?_,P.hull_cuts hj T.common,P.hull_primitive hj hz⟩
    rw [P.hull_action]
    exact ⟨T.strong,rfl⟩
  · intro l u h
    simp_rw [P.hull_error,P.hull_action] at h
    exact Threshold.Contact.no_transfer bad mk h

theorem hull_stable (id : P.Identity) (h : Threshold.Contact.Strict P.F P.θ)
    {U : Type*} [AddCommGroup U] [Module ℝ U] :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (A : Piece ⊤ (Mark.second (⊤ : LieIdeal ℝ V)) U)
      (b : FirstMap e (avg P.θ) (⊤ : LieIdeal ℝ V)),
      residual (P.hull hj).shift.koopman P.θ A C b ⊤ = ⊥ ∧
      stable (residual (P.hull hj).shift.koopman P.θ A C b) = ⊥ := by
  intro _ _
  rw [P.hull_action]
  exact Threshold.Contact.stable_zero (P.marked id) h

end Family

end QINilpotent.PaperI.Examples.Heis
