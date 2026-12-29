module

public import QINilpotent.PaperI.MovingObserve.Entries
public import QINilpotent.PaperI.MovingScales.Theorem

/-! Ordered products as continuous observables, uniformly bounded at all positive radii. -/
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

variable (φ : Kernel W.e) {l : ℕ} (p : Fin l → Dual ℝ (letters Q)) (X : Fin l → letters Q)

noncomputable def observable (q : Fin l → ℝ) (ω : Ω) :=
  ∏ i, entry Φ W hc T π ν φ (p i) (X i) (q i) ω

omit [IsInvInvariant ν] [IsMulRightInvariant ν] in
theorem observable_cont (q : Fin l → ℝ) (hq : ∀ i, 0 < q i) :
    Continuous (observable Φ W hc T π ν φ p X q) :=
  continuous_finsetProd _ fun i _ => entry_cont Φ W hc T π ν φ (p i) (X i) (hq i)

noncomputable def readings (ω : Ω) (i : Fin l) := scalar Φ W hc (p i) (π ω).val

omit [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω] in
theorem joint_as_test (χ : Kernel W.e) (r : ℝ) (ω : Ω)
    (q : Fin l → ℝ) (hq : ∀ i, 0 < q i) :
    joint W ν χ φ X (readings Φ W hc T π p ω) r q = test ν χ (fun z =>
      observable Φ W hc T π ν φ p X q ((T.motion π).act (sourceMap Φ W hc (W.D.δ r z)) ω)) := by
  simp only [joint,weight,readings,observable,entry_rebase Φ W hc T π ν φ _ _ (hq _)]

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (inv : (T.motion π).Invariant μ)

include inv in
omit [T2Space Ω] in
theorem observable_bound :
    ∃ B, ∀ q, (∀ i, 0 < q i) → ∀ ω, |observable Φ W hc T π ν φ p X q ω| ≤ B := by
  choose A a₀ a using fun i => entry_bound Φ W hc T π ν φ (p i) (X i) inv
  obtain ⟨B,hB,b⟩ := upper_constant A
  refine ⟨B^(Finset.univ : Finset (Fin l)).card,fun q hq ω => prod_bound _ fun i _ => ?_⟩
  exact (a i _ (hq i) ω).trans (b i)

end QINilpotent.PaperI.Moving
