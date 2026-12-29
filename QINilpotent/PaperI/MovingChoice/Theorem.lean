module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import QINilpotent.PaperI.MovingChoice.Invariance

/-! Ergodic decomposition on compact metrizable spaces, with continuous integration against the component parameter. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

open Hull.Decomposition
universe u
variable {G : Type*} {Ω : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω]
    (T : Motion G Ω)

namespace Motion

structure Resolution (T : Motion G Ω) (μ : Measure Ω)
    {K : Type*} [TopologicalSpace K] [MeasurableSpace K] (σ : Measure K) where
  law : K → ProbabilityMeasure Ω
  cont : Continuous law
  inv : ∀ k, T.Invariant (law k)
  erg : ∀ᵐ k ∂σ, T.Ergodic (law k)
  formula : ∀ f : C(Ω,ℝ), (∫ ω, f ω ∂μ) = ∫ k, ∫ ω, f ω ∂(law k : Measure Ω) ∂σ

theorem decompose {μ : Measure Ω} [IsProbabilityMeasure μ] (inv : T.Invariant μ) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K)
      (_ : SecondCountableTopology K) (_ : MeasurableSpace K) (_ : BorelSpace K)
      (σ : Measure K) (_ : IsProbabilityMeasure σ), Nonempty (T.Resolution μ σ) := by
  have hcnt : SecondCountableTopology (ProbabilityMeasure Ω) := inferInstance
  let K := ↥(T.laws ⊤)
  have hc : CompactSpace K := isCompact_iff_compactSpace.mp (T.laws_closed ⊤).isCompact
  let _ : MeasurableSpace K := borel K
  have hb : BorelSpace K := ⟨rfl⟩
  let ν : ProbabilityMeasure Ω := ⟨μ,inferInstance⟩
  let x : K := ⟨ν,(T.mem_top ν).mpr inv⟩
  obtain ⟨σ,c,v⟩ := maximal_variance T.observable x
  have ext := extreme_ae T.observables_separate v
  refine ⟨K,_,inferInstance,hc,inferInstance,_,hb,σ,inferInstance,
    ⟨⟨Subtype.val,continuous_subtypeVal,fun y => (T.mem_top _).mp y.property,
      ext.mono fun _ hy => T.ergodic_extreme hy,fun f => ?_⟩⟩⟩
  exact (c f).symm

end Motion

end QINilpotent.PaperI.Hull
