module

public import QINilpotent.PaperI.TraceRows.Basic

/-! Consequences of the undamped trace needed for transport and for the subsequent comparison of the passive forms. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U : Type*} [AddCommGroup U] [Module ℝ U] (T : Triple U ℝ) (B : Submodule ℝ U)

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] (S : Action G (Hilbert μ)) (J : Subgroup G)
    (f : Dual ℝ U → G → Hilbert μ) (w : Dual ℝ U → G → ℝ≥0∞ → ℝ)

def Condition {ι : Type*} [Fintype ι] (i : ι → U) :=
  ∀ x ∈ T.first, ∑ j, T.T (i j) x (i j) = 0

def TraceCondition {L ι : Type*} [AddCommGroup L] [Module ℝ L] [Fintype ι]
    (m : L →ₗ[ℝ] U) (v : Basis ι ℝ L) :=
  Condition T (fun i => m (v i))

structure Result : Prop where
  primitive : ∀ l ∈ mixed T B, ∃ p : Hilbert μ, PolyMoments μ p ∧
    ∀ g ∈ J, S.T g p - p = f l g
  regular : ∃ t : ℝ, 0 ≤ t ∧ t < 1/2 ∧ ∀ l ∈ (radical T).dualAnnihilator, PowerOn J (w l) t
  second : ∀ l ∈ Traces.second T B, ∀ s : ℝ, 1/2 < s → PowerOn J (w l) s
  third : ∀ l ∈ Traces.third T B, ∀ s : ℝ, 1/2 < s → PowerOn J (w l) s
  outer : ∀ l ∈ Traces.outer T B, ∀ s : ℝ, 1/2 < s → PowerOn J (w l) s
  measured : ∀ l ∈ T.common.dualAnnihilator, ∀ s : ℝ, 3/4 < s → PowerOn J (w l) s

end QINilpotent.PaperI.Traces
