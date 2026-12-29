module

public import QINilpotent.PaperI.MovingResult.Exists
public import QINilpotent.PaperI.MovingResult.Law

/-! A limit in a compact regular family has a lift modulo the common kernel, with no restriction on the chosen origins. -/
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

variable {B : Set G} {E : Set H} (T : Family e d B E)
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] (π : Ω ≃ₜ T.carrier)
variable [MeasurableSpace Ω] [BorelSpace Ω]

variable (FR : Estimates.Heat.Input.{0,w})
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G)) (r₀ : IsCompact E) (r₁ : E ∈ 𝓝 (1 : H))
    {R : ℕ → ℝ} {ω : ℕ → Ω} (hr : Tendsto R atTop atTop)
    (cone : ConeLimit Φ R (fun j => (π (ω j)).val))


include FR b₀ b₁ r₀ r₁ hr cone

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem moving_cone : LiftsModulo Φ := by
  let W := Free.model (letters Q) (Nat.succ_pos (c+m))
  have hc : c ≤ c+m+1 := by omega
  have le : m ≤ c+m+1 := by omega
  let _ := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  let _ := borel W.G
  have : BorelSpace W.G := ⟨rfl⟩
  let _ := borel W.L
  have : BorelSpace W.L := ⟨rfl⟩
  have : LocallyCompactSpace W.G := W.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  let ν : Measure W.G := Measure.haar
  have : IsHaarMeasure ν := inferInstanceAs (IsHaarMeasure (Measure.haar : Measure W.G))
  have : IsInvInvariant ν := haar_inv W.e W.D ν W.H.smooth
  have : IsMulRightInvariant ν := haar_right W.e W.D ν W.H.smooth
  obtain ⟨χ,_⟩ := Mollifier.small W.e ν (univ_mem : univ ∈ 𝓝 (1 : W.G))
  obtain ⟨s,μ,hs,pos,lim,inv⟩ := limit_exists Φ W hc T π ν χ (ω := ω) hr
  obtain ⟨K,tK,sep,comp,cnt,mK,bK,σ,hσ,⟨D₀⟩⟩ := (T.motion π).decompose inv
  exact (moving_law Φ W hc T π ν χ D₀ FR le b₀ b₁ r₀ r₁ hr cone
    hs.tendsto_atTop pos lim).1

end QINilpotent.PaperI.Moving
