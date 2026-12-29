module

public import QINilpotent.PaperI.MovingComponent.Block

/-! A component velocity realises the prescribed continuous jet. Its first-layer marking is the averaged jet on all source vectors. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

open Hull
universe u
variable {G : Type*} {L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

variable {P Q} (Φ : Identification P Q)

variable {B : Set G} {E : Set H} (T : Family e d B E)
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] (π : Ω ≃ₜ T.carrier)

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
    (inv : (T.motion π).Invariant μ) (erg : (T.motion π).Ergodic μ)
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G)) (r₀ : IsCompact E) (r₁ : E ∈ 𝓝 (1 : H))

include erg

theorem component_limit :
    ∃ Ψ : L →L[ℝ] M, (T.data π inv).GradedLimit P Q
      ((Q.pr 0).comp (jetMean T π μ).toLinearMap) Ψ := by
  obtain ⟨θ,hθ⟩ := T.field π (μ : Measure Ω)
  have v : (T.data π inv).Velocity e θ :=
    fun a => (T.line_rate π (μ := (μ : Measure Ω)) a).congr (fun _ => ae_eq_refl _)
      (ae_eq_refl _) (hθ a).1
  rw [jetMean_eq T π μ (fun a => (hθ a).1)]
  exact v.scaling Q (T.acts π inv) inv.strong P (inv.stationary erg) (T.joint π inv)

include b₀ b₁ r₀ r₁ in
theorem component_marked (P : Split C) (Q : Split D) :
    ∃ θ : L →ₗ[ℝ] Values M (Hilbert (μ : Measure Ω)),
      (T.data π inv).Marked e inv.koopman θ ∧
      (∀ a, PolyMoments (μ : Measure Ω) (rep (θ a))) ∧
      (jetMean T π μ).toLinearMap = (Mark.mean _).comp θ := by
  obtain ⟨θ,hθ⟩ := T.field π (μ : Measure Ω)
  have v : (T.data π inv).Velocity e θ :=
    fun a => (T.line_rate π (μ := (μ : Measure Ω)) a).congr (fun _ => ae_eq_refl _)
      (ae_eq_refl _) (hθ a).1
  have act := T.acts π inv
  have stat := inv.stationary erg
  have j := T.joint π inv
  obtain ⟨Ψ,s⟩ := v.scaling Q act inv.strong P stat j
  have w := ae_of_all (μ : Measure Ω) (T.word π inv)
  exact ⟨θ,⟨v,act,inv.strong,stat,(T.data π inv).bounds Q e j,
    s.limit.dimension b₀ b₁ r₀ r₁ w, by
      rw [Cocycle.derived_top D]
      exact s.first_onto (s.limit.surjective b₀ b₁ r₀ r₁ w)⟩,fun a => (hθ a).2,
    jetMean_eq T π μ (fun a => (hθ a).1)⟩

end QINilpotent.PaperI.Moving
