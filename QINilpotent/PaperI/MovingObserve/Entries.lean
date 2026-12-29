module

public import QINilpotent.PaperI.MovingSource.Scalar
public import QINilpotent.PaperI.MovingAbove.Test

/-! The smoothed derivative at an arbitrary base point is a fixed continuous observable of the rebased map. -/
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

variable (φ : Kernel W.e) (p : Dual ℝ (letters Q)) (X : letters Q) {q : ℝ} (hq : 0 < q)

noncomputable def entry (q : ℝ) (ω : Ω) :=
  test ν (cut W X φ) (fun y => q⁻¹ * scalar Φ W hc p (π ω).val (W.D.δ q y))

include hq

omit [IsInvInvariant ν] [IsMulRightInvariant ν] in
theorem entry_cont : Continuous (entry Φ W hc T π ν φ p X q) := by
  have : LocallyCompactSpace W.G := W.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  apply test_continuous
  exact continuous_const.mul ((scalar_cont Φ W hc T π p).comp
    (continuous_fst.prodMk ((W.D.continuous hq).comp continuous_snd)))

omit [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω] in
theorem entry_rebase (ω : Ω) (x : W.G) :
    entry Φ W hc T π ν φ p X q ((T.motion π).act (sourceMap Φ W hc x) ω) =
      grad W ν φ q X (scalar Φ W hc p (π ω).val) x := by
  have hs : Continuous (scalar Φ W hc p (π ω).val) :=
    (scalar_cont Φ W hc T π p).comp (continuous_const.prodMk continuous_id')
  rw [grad_increment W ν φ X hq hs]
  simp only [entry,T.rebase π,scalar_rebased]

omit [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω] in
theorem entry_grad (ω : Ω) :
    entry Φ W hc T π ν φ p X q ω = grad W ν φ q X (scalar Φ W hc p (π ω).val) 1 := by
  have h := entry_rebase Φ W hc T π ν φ p X hq ω 1
  rwa [map_one,Hull.Motion.one] at h

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (inv : (T.motion π).Invariant μ)

omit hq [T2Space Ω] in
include inv in
theorem entry_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q, 0 < q → ∀ ω, |entry Φ W hc T π ν φ p X q ω| ≤ B := by
  obtain ⟨K,hK⟩ := scalar_lip Φ W hc T π inv p
  obtain ⟨B,hB,b⟩ := grad_bound W ν φ X K
  refine ⟨B,hB,fun q hq ω => ?_⟩
  rw [entry_grad Φ W hc T π ν φ p X hq]
  exact b (hK _) hq _

end QINilpotent.PaperI.Moving
