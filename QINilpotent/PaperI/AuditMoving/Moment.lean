module

public import QINilpotent.PaperI.AuditMoving.Lower

/-! Ordered moments by comparison of the two ends of the geometric telescope. No independence of unrelated matrix entries is used. -/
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

variable (χ : Kernel W.e) (mass : (∫ x, χ.val x ∂ν) = 1)

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
    (inv : (T.motion π).Invariant μ)
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    {σ : Measure K} [IsProbabilityMeasure σ]
    (D₀ : (T.motion π).Resolution μ σ)

variable {R : ℕ → ℝ} {ω : ℕ → Ω} (pos : ∀ i, 0 < R i) (hr : Tendsto R atTop atTop)
    (lim : TestLimit W ν (T.motion π) (sourceMap Φ W hc) χ R ω μ)

open Radii

include inv D₀ pos hr lim mass

theorem ordered_moment_weight {ι : Type*} [Fintype ι] (b : Basis ι ℝ (letters Q))
    {l : ℕ} (w : Fin l → ι) (p : Fin l → Dual ℝ (letters Q))
    (above : ∀ i x, Tendsto (fun j => (R j)⁻¹ *
      scalar Φ W hc (p i) (π (ω j)).val (W.D.δ (R j) x))
      atTop (𝓝 (character W (p i) x)))
    {κ : ℝ} (hp : 0 < κ) (hn : κ < 1)
    (slow : ∀ i j, i < j → Fixed Φ (fun k => (π (ω k)).val) (p i) (b (w j)) κ) :
    (∫ k, ∏ i, p i (block Φ T π (D₀.law k) (b (w i))) ∂σ) = ∏ i, p i (b (w i)) := by
  let F (k : ℕ) := readings Φ W hc T π p (ω k)
  let X (i : Fin l) := b (w i)
  have lip (i) : ∃ K : ℝ≥0, ∀ k, LipschitzWith K (F k i) := by
    obtain ⟨K,hK⟩ := scalar_lip Φ W hc T π inv (p i)
    exact ⟨K,fun k => hK (ω k)⟩
  obtain ⟨φ,_⟩ := Mollifier.small W.e ν (univ_mem : univ ∈ 𝓝 (1 : W.G))
  obtain ⟨B,hB,env⟩ := uniform_bounds W ν b w φ F hp hn lip
    (fun i j h => slow_of_fixed Φ W hc b _ (slow i j h))
  obtain ⟨a,s⟩ := spacing l (gain_pos n hp)
  symm
  exact ordered_limits s env hr
    (upper_limit_weight W ν pos p X lip above χ mass φ a)
    (fun k => fixed_limit_weight Φ W hc T π ν φ.test p X lim (low a k)
      (fun i => zero_lt_one.trans_le (low_one a k i)))
    (lower_limit Φ W hc T π ν φ p X inv D₀ s.positive)

end QINilpotent.PaperI.Moving
