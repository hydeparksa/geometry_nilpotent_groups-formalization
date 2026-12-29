module

public import QINilpotent.PaperI.AuditMoving.Upper

/-! For any fixed finite vector of radii, weak convergence gives convergence of the corresponding joint averages. -/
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

variable [MeasurableSpace Ω] [BorelSpace Ω]
    {R : ℕ → ℝ} {ω : ℕ → Ω} {μ : ProbabilityMeasure Ω} {χ : Kernel W.e}
    (pos : ∀ i, 0 < R i)
    (lim : TestLimit W ν (T.motion π) (sourceMap Φ W hc) χ R ω μ)

include lim

omit [BorelSpace Ω] in
theorem fixed_limit_weight (q : Fin l → ℝ) (hq : ∀ i, 0 < q i) :
    Tendsto (fun j => joint W ν χ φ X (readings Φ W hc T π p (ω j)) (R j) q) atTop
      (𝓝 (∫ x, observable Φ W hc T π ν φ p X q x ∂(μ : Measure Ω))) := by
  simp_rw [joint_as_test Φ W hc T π ν φ p X χ _ _ q hq]
  exact lim ⟨_,observable_cont Φ W hc T π ν φ p X q hq⟩

end QINilpotent.PaperI.Moving
