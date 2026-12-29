module

public import QINilpotent.PaperI.MovingOrdered.Moment
public import QINilpotent.PaperI.MovingOrdered.Definition

/-! Paper I §18, le:ordered. Every weak limit of the moving smooth laws satisfies the ordered moment identities, for products of every finite length. -/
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
    (D₀ : (T.motion π).Resolution μ σ)


attribute [local instance] gradedMetric graded_left
  Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient

variable (le : m ≤ n) {ι : Type*} [Fintype ι]
    (f : Flag.Frame (extension Q W le).stratified.tensor ι)
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G)) (r₀ : IsCompact E) (r₁ : E ∈ 𝓝 (1 : H))
    {R : ℕ → ℝ} {ω : ℕ → Ω} (hr : Tendsto R atTop atTop)
    (cone : ConeLimit Φ R (fun j => (π (ω j)).val))

variable {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) (pos : ∀ i, 0 < R (s i))
    (lim : Tendsto (fun i => orbitLaw W ν (T.motion π) (sourceMap Φ W hc) χ
      (R (s i)) (ω (s i))) atTop (𝓝 μ))

include b₀ b₁ r₀ r₁ inv hr cone D₀ hs pos lim

theorem le_ordered : OrderMoments f σ (fun k => block Φ T π (D₀.law k)) := by
  obtain ⟨κ,hp,hn,flag⟩ := fixedflag_hull Φ b₀ b₁ r₀ r₁ W hc le f hr T
    (fun j => (π (ω j)).property) cone
  intro l w p h
  refine ordered_moment Φ W hc T π ν χ inv D₀ (R := R ∘ s) (ω := ω ∘ s) pos
    (hr.comp hs) lim f.e w p ?_ hp hn ?_
  · intro i x
    exact (cone.scalar_limit W hc hr (p i) x).comp hs
  · intro i j hij
    obtain ⟨k,he,hk⟩ := h i j hij
    rw [he]
    obtain ⟨a,A,hA,t,u⟩ := flag k (w j) hk
    exact ⟨a ∘ s,A,hA,t.comp hs,fun l => u (s l)⟩

end QINilpotent.PaperI.Moving
