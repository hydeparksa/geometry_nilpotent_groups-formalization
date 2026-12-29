module

public import QINilpotent.PaperI.MovingResult.Agreement
public import QINilpotent.PaperI.MovingLift.Component

/-! Paper I, th:moving for an arbitrary weak limit of the prescribed smooth averages, and any ergodic decomposition with compact parameter space. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

open Hull
universe u w
variable {G : Type*} {L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

variable {P Q} (Φ : Identification P Q)
    {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n)

variable {B : Set G} {E : Set H} (T : Family e d B E)
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] (π : Ω ≃ₜ T.carrier)
variable [MeasurableSpace W.G] [BorelSpace W.G] (ν : Measure W.G)
    [IsHaarMeasure ν] [IsInvInvariant ν] [IsMulRightInvariant ν]

variable (χ : Mollifier W.e ν)

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
    (inv : (T.motion π).Invariant μ)
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    {σ : Measure K} [IsProbabilityMeasure σ]
    [CompactSpace K] (D₀ : (T.motion π).Resolution μ σ)


attribute [local instance] gradedMetric graded_left
  Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient

variable (FR : Estimates.Heat.Input.{0,w}) (le : m ≤ n)
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G)) (r₀ : IsCompact E) (r₁ : E ∈ 𝓝 (1 : H))
    {R : ℕ → ℝ} {ω : ℕ → Ω} (hr : Tendsto R atTop atTop)
    (cone : ConeLimit Φ R (fun j => (π (ω j)).val))


variable {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) (pos : ∀ i, 0 < R (s i))
    (lim : Tendsto (fun i => orbitLaw W ν (T.motion π) (sourceMap Φ W hc) χ
      (R (s i)) (ω (s i))) atTop (𝓝 μ))

include b₀ b₁ r₀ r₁ FR le hr cone D₀ hs pos lim

theorem moving_law : LiftsModulo Φ ∧ (Agrees T π D₀ P Q → Lifts Φ) := by
  have inv := invariant_limit (source_cont Φ W hc) (hr.comp hs) pos lim (source_onto Φ W hc)
  obtain ⟨f⟩ := Flag.frame (extension Q W le).stratified.tensor
  have mom : OrderMoments f σ (fun k => block Φ T π (D₀.law k)) :=
    le_ordered Φ W hc T π ν χ inv D₀ le f b₀ b₁ r₀ r₁ hr cone hs pos lim
  exact law_mod_common Φ W T π D₀ le mom
    (D₀.erg.mono fun k ek => component_liftable Φ T π (D₀.inv k) ek b₀ b₁ r₀ r₁ FR)

end QINilpotent.PaperI.Moving
