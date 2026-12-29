module

public import QINilpotent.PaperI.AreaMoments.Complex
public import QINilpotent.PaperII.Decay.Moments

/-! Recovering a uniform estimate on a subspace from high tests and individual tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open PaperII Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {d u : ℝ} {w v : Family e μ}
variable {T : Submodule ℝ (Kernel e)} {K : Set L} {φ : Kernel e}
variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)]

theorem UniformTests.of_high (h : High (Square μ) (ν.map e.exp.symm) w)
    (fixed : ∀ ψ ∈ T, Squares (fun n => w n ψ)) : UniformTests T w := by
  obtain ⟨m,hm⟩ := h
  let p := Module.finBasis ℝ (Decay.polys L m)
  let l := fun j => Decay.moment (e := e) (Ω := univ) ν (p j)
  have hc (j) : ControlledComplex (l j) := by
    have eq : l j = density (e := e) (Ω := univ) (ν.map e.exp.symm)
        (show Poly m (p j).val from (p j).property).smooth.continuous :=
      LinearMap.ext (fun φ => Decay.moment_chart ν (p j) φ)
    rw [eq]
    exact density_control _
  refine UniformTests.finite l Finset.univ ?_ hc fixed
  intro K hK
  obtain ⟨b,M,hM,hb⟩ := tested_major hm hK
  refine ⟨b,M,hM,fun ψ ht hs ha n => hb ψ hs ?_ ha n⟩
  have hz : Decay.moments ν e univ m ψ = 0 := by
    have hx := (Submodule.mem_inf.mp ht).2
    rw [Submodule.mem_iInf] at hx
    exact funext fun j => LinearMap.mem_ker.mp
      (((Submodule.mem_iInf _).mp (hx j)) (Finset.mem_univ _))
  intro q hq
  have he := Decay.moment_zero ν hz (⟨q,hq⟩ : Decay.polys L m)
  rwa [Decay.moment_chart] at he

end QINilpotent.PaperI.Areas
