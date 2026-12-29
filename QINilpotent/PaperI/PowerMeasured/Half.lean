module

public import QINilpotent.PaperI.PowerMeasured.Data
public import QINilpotent.PaperI.ListInside.Shifted

/-! The derivative of the first observation at its own length is a shifted stationary field. This pays for all the extra equations on half-weight letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U Z ι κ τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {X : ι → L} {x : ι → U}
    {t : Triple U Z} {u : Dual ℝ U → G → Hilbert μ}
variable {f : Flag.Frame t κ} {w : ι → ℚ} {σ : DyadicLaw G} {a : ι → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis ι ℝ V)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {θ : ℝ} (M : Measured S e (fun j => i (v j)) x t u)
    (letters : Letters σ e (fun j => i (v j)) (fun j => travel θ (w j)))

include H hν in
theorem System.differentiated (sys : System S e (fun j => i (v j)) x T u)
    (list : Letters σ e (fun j => i (v j)) a) (l : Dual ℝ U) (j : ι) :
    High (Square μ) (ν.map e.exp.symm) (Estimates.D (stratifiedLaw H) (i (v j))
      (observe ν σ e (a j) (sys.R.first.map l))) := by
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨_,_,shr⟩ := list.shrinks H v
  have E := sys.equations j
  have d := (list.letter sys.R.strong sys.R.P j).at_height ν (stratifiedLaw H)
    (sys.R.regular l).continuous (E.row_velocity l)
  have he : Estimates.D (stratifiedLaw H) (i (v j))
      (observe ν σ e (a j) (sys.R.first.map l)) =
      paired ν (shifted σ S (E.speed l)) (shifted_cont σ sys.R.strong _) :=
    funext fun n => LinearMap.ext (d n)
  rw [he]
  exact (shr.tested_single sys.R.strong sys.R.P (stratifiedLaw H) hν (E.speed_poly l)).high

include hν letters H in
theorem Measured.halves (f : Flag.Frame t κ) :
    Halves f H v (ν.map e.exp.symm) (M.source ν σ) w := by
  intro j k hj _
  have E := (M.sys 0).differentiated H v hν letters (reading f k) j
  rw [hj,travel_half] at E
  exact E

end QINilpotent.PaperI.Powers
