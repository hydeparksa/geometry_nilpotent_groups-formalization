module

public import QINilpotent.PaperI.PowerList.Margin
public import QINilpotent.PaperI.ReturnWindow.Fields

/-! The velocities from the comparison equations have one common return primitive on the eligible letters of each tested row. -/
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
    (H : Stratified e δ i c) [Fintype ι] (v : Basis ι ℝ V)
variable {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] {S : Action G (Hilbert μ)}
    {m : ι → U} {T : Triple U ℝ} {u : Dual ℝ U → G → Hilbert μ}
    {σ : DyadicLaw G} {a : ι → ℝ} {d : ℝ}
    (sys : System S e (fun j => i (v j)) m T u)
    (letters : Letters σ e (fun j => i (v j)) a)
variable [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {s : ℝ} {l : Dual ℝ U}
    (old : BoxCost d (sample σ (sys.R.row l))) (hs : 0 < s)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [BorelSpace L] [IsProbabilityMeasure μ]
    [MeasurableSpace G] [BorelSpace G] in
theorem high_bounded {ρ : Measure L} {z : Estimates.Family e μ}
    (h : High (Square μ) ρ z) : High (BoundedSeq μ) ρ z := by
  obtain ⟨m,h⟩ := h
  refine ⟨m,fun K hK => ?_⟩
  obtain ⟨k,B,hB,h⟩ := h K hK
  exact ⟨k,B,hB.bounded,h⟩

namespace System

include hν H letters old hs

theorem windows
    (test : High (Square μ) (ν.map e.exp.symm) (observe ν σ e s (sys.R.first.map l))) :
    ∃ p : ℕ → Hilbert μ, ∀ j, s < a j → ∃ q : ℕ → Hilbert μ,
      ReturnWindow e S (i (v j)) (a j) s ((sys.equations j).speed l) p q :=
  Returns.windows hν H v letters (sys.R.regular l).continuous (sys.R.row_add l) old
    (fun j => (sys.equations j).row_velocity l) (fun j => sys.centred j l)
    (fun j => (sys.equations j).speed_poly l) hs test

end System

end QINilpotent.PaperI.Powers
