module

public import QINilpotent.PaperI.AuditMoving.Physical
public import QINilpotent.PaperI.AuditMoving.Ordered

/-! Paper I, th:moving for an arbitrary weak limit of the prescribed smooth averages, and any ergodic decomposition with compact parameter space. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal ContDiff

open Hull
universe u w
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
variable [MeasurableSpace L] [BorelSpace L] {η : Measure L} [IsAddHaarMeasure η]
    {φ : L → ℝ} (sm : ContDiff ℝ ∞ φ) (co : HasCompactSupport φ) (mass : (∫ y, φ y ∂η) = 1)

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
    (inv : (T.motion π).Invariant μ)
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    {σ : Measure K} [IsProbabilityMeasure σ]
    [CompactSpace K] (D₀ : (T.motion π).Resolution μ σ)


attribute [local instance] gradedMetric graded_left
  Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient

variable (FR : Estimates.Heat.Input.{0,w})
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G)) (r₀ : IsCompact E) (r₁ : E ∈ 𝓝 (1 : H))
    {R : ℕ → ℝ} {ξ : ℕ → Ω} (hr : Tendsto R atTop atTop)
    (cone : ConeLimit Φ R (fun j => (π (ξ j)).val))


variable {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) (pos : ∀ i, 0 < R (s i))
    (lim : ScaledLimit (T.motion π) η φ P (R ∘ s) (ξ ∘ s) μ)

include b₀ b₁ r₀ r₁ FR sm co mass hr cone D₀ hs pos lim

theorem moving_density : LiftsModulo Φ ∧ (Agrees T π D₀ P Q → Lifts Φ) := by
  let W := Free.model (letters Q) (Nat.succ_pos (c+m))
  have hc : c ≤ c+m+1 := by omega
  have le : m ≤ c+m+1 := by omega
  let _ := borel W.G
  have : BorelSpace W.G := ⟨rfl⟩
  obtain ⟨ν,χ,haar,invν,right,mass',h⟩ := lim.transfer Φ W hc sm co mass (hr.comp hs) pos
  have inv := h.invariant (source_cont Φ W hc) (hr.comp hs) pos (source_onto Φ W hc)
  obtain ⟨f⟩ := Flag.frame (extension Q W le).stratified.tensor
  have mom : OrderMoments f σ (fun k => block Φ T π (D₀.law k)) :=
    le_ordered_weight Φ W hc T π ν χ mass' inv D₀ le f b₀ b₁ r₀ r₁ hr cone hs pos h
  exact law_mod_common Φ W T π D₀ le mom
    (D₀.erg.mono fun k ek => component_liftable Φ T π (D₀.inv k) ek b₀ b₁ r₀ r₁ FR)

end QINilpotent.PaperI.Moving
