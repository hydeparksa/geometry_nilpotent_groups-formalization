module

public import QINilpotent.PaperI.PowerList.Slow

/-! Testing the long square and every short square simultaneously gives a strict mixed row on the entire list. -/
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
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    [SFinite ν] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (ρ : Measure L) [IsAddHaarMeasure ρ]

namespace System

include H sys rays letters

theorem slow_high (j : ι) :
    High (Square μ) ρ (observe ν σ e (1-3*ε/2)
      (sys.R.first.map (lead T (m none) (m (some j))))) := by
  have s := sys.slow H v rays letters
  let I := letters.letter sys.R.strong sys.R.P
  have h₁ : (sys.B none).i ∈ D := (sys.marks none).symm ▸ rays.long
  have hh := s.third_high ν ρ H v (fun k => ⟨_,sys.equations k,by
    cases k with
    | none => exact Or.inl ⟨⟨I none⟩,h₁⟩
    | some k => exact Or.inr ⟨I (some k)⟩⟩)
  have he := s.row_high ν ρ H (sys.equations none) (sys.equations (some j))
    (I none) (I (some j)) h₁ hh
  let Z (l : Dual ℝ U) := observe ν σ e (1-3*ε/2) (sys.R.first.map l)
  have he' : High (Square μ) ρ (Z (lead T (sys.B none).i (sys.B (some j)).i)) := he
  rw [sys.marks,sys.marks] at he'
  exact he'

end System

end QINilpotent.PaperI.Powers
