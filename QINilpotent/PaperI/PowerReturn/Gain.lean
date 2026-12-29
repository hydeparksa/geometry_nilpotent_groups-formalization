module

public import QINilpotent.PaperI.PowerReturn.Power

/-! Apply the return theorem to every short flow, keeping the two short indices independent. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {G L ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {w : ι → L}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis (Option ι) ℝ V)
variable {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] {S : Action G (Hilbert μ)}
    {m : Option ι → U} {T : Triple U ℝ} {u : Dual ℝ U → G → Hilbert μ}
    {σ : DyadicLaw G} {D E : Submodule ℝ U} {ε : ℝ}
    (sys : System S e (fun j => i (v j)) m T u)
variable (rays : SlowRays e (fun j => i (v j)) m T u D E ε)
    (letters : Letters σ e (fun j => i (v j)) (slowLengths ε))
variable [FiniteDimensional ℝ U] [IsProbabilityMeasure μ]

namespace System

include H sys letters rays in
theorem slow_gain (j k : ι) :
    RayGain e (fun x p => size p (u (lead T (m none) (m (some j))) x)) (i (v (some k))) := by
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let ν : Measure G := haar
  have hν := haar_log e δ ν H.smooth
  have := haar_right e δ ν H.smooth
  have := haar_inv e δ ν H.smooth
  let l := lead T (m none) (m (some j))
  have hh := sys.slow_high H v rays letters ν (ν.map e.exp.symm) j
  have ho := ((sys.slow H v rays letters).raw.map l).cost (sys.R.first.map l)
  exact sys.gain H v letters hν (l := l) ho (s := 1-3*ε/2)
    (by linarith [rays.small]) hh (some k) (by rw [slowLengths]; linarith [rays.pos])

end System

end QINilpotent.PaperI.Powers
