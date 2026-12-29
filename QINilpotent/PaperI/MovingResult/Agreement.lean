module

public import QINilpotent.PaperI.MovingLift.Graded
public import QINilpotent.PaperI.MovingLift.Average
public import QINilpotent.PaperI.MovingOrdered.Theorem

/-! Agreement on the source common kernel, expressed directly in terms of component velocities. -/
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
variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
    (inv : (T.motion π).Invariant μ)
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    {σ : Measure K} [IsProbabilityMeasure σ]
    [CompactSpace K] (D₀ : (T.motion π).Resolution μ σ)


attribute [local instance] gradedMetric graded_left
  Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient



noncomputable def marking (P : Split C) (Q : Split D) (k : K) :
    P.Layer 0 →ₗ[ℝ] Q.Layer 0 :=
  (Q.project 0).comp ((jetMean T π (D₀.law k)).toLinearMap.comp (P.Layer 0).subtype)

def Agrees (P : Split C) (Q : Split D) : Prop :=
  ∃ U : P.Layer 0 →ₗ[ℝ] Q.Layer 0,
    ∀ᵐ k ∂σ, ∀ x ∈ common P, marking T π D₀ P Q k x = U x

omit [CompactSpace Ω] [BorelSpace K] [CompactSpace K] [IsProbabilityMeasure σ] [T2Space Ω] [SecondCountableTopology Ω] in
theorem Agrees.packed (le : m ≤ n) (h : Agrees T π D₀ P Q) :
    ∃ U : Module.End ℝ (letters Q), ∀ᵐ k ∂σ, ∀ x ∈ (extension Q W le).stratified.tensor.common,
      block Φ T π (D₀.law k) x = U x := by
  obtain ⟨U,he⟩ := h
  refine ⟨(pack Q).toLinearMap.comp (U.comp (Φ.symm.block.comp (letters Q).subtype)),?_⟩
  filter_upwards [he] with k hk x hx
  have hc : x.val ∈ common Q := (packed_common Q W le _).mp hx
  have hy := hk _ ((block_common Φ.symm _).mpr hc)
  change Q.project 0 (jetMean T π (D₀.law k) (Φ.symm.block x.val).val) = _ at hy
  rw [block_value] at hy
  exact congrArg (pack Q) hy

omit [T2Space Ω] [SecondCountableTopology Ω] in
theorem law_mod_common (le : m ≤ n) {ι : Type*} [Fintype ι]
    {f : Flag.Frame (extension Q W le).stratified.tensor ι}
    (mom : OrderMoments f σ (fun k => block Φ T π (D₀.law k)))
    (lift : ∀ᵐ k ∂σ, Liftable Φ (block Φ T π (D₀.law k))) :
    LiftsModulo Φ ∧ (Agrees T π D₀ P Q → Lifts Φ) := by
  have c (x : letters Q) := (block_cont Φ T π x).comp D₀.cont
  constructor
  · obtain ⟨B,hB,p⟩ := mom.mod_common Φ c lift
    refine ⟨B,hB,fun x => ?_⟩
    rw [block_project]
    exact (packed_common Q W le _).mp (p x)
  · intro h
    obtain ⟨U,he⟩ := h.packed Φ W T π D₀ le
    exact (mom.full Φ c lift he).lifts

end QINilpotent.PaperI.Moving
