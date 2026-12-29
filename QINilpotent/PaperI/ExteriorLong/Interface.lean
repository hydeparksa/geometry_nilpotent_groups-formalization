module

public import QINilpotent.PaperI.ExteriorRow.Theorem
public import QINilpotent.PaperI.PowerPhysical.Identify

/-! The estimate on the long letter of the commuting pair. The
normalisation is chosen so that a change of lists retains height one. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry Ordered Loops
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {c : ℕ} (C : CentralFiltration e c)

def LongLetter (m : ℕ) (Y Z : L) (a : ℝ) (f : G → Hilbert μ) (hf : Continuous f) : Prop :=
  ∀ {k : ℕ} (W : Geometry.Free.Model (Bool → ℝ) k) (v : Basis Bool ℝ (Bool → ℝ))
    (lc : c ≤ k) (_lm : m ≤ k) [MeasurableSpace W.L] [BorelSpace W.L]
    [MeasurableSpace W.G] [BorelSpace W.G] (ν : Measure W.G)
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant],
    IsAddHaarMeasure (ν.map W.e.exp.symm) →
    let r := W.hom C lc (v.constr ℝ fun j => cond j Z Y)
    let σ := weighted W.substitution v (fun j => cond j (2*(a-1)) a)
    High (Square μ) (ν.map W.e.exp.symm)
      (letter W.H v false (atHeight 1
        (sampled W.e ν σ (f ∘ r) (hf.comp (W.cont _ _ _)))))

end Exterior

end QINilpotent.PaperI
