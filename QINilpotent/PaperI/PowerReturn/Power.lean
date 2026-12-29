module

public import QINilpotent.PaperI.PowerReturn.Window
public import QINilpotent.PaperI.ReturnWindow.Power

/-! For every longer letter the tested row gains precisely the ratio of the two exponents. -/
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

namespace System

include hν H letters old hs

theorem power
    (test : High (BoundedSeq μ) (ν.map e.exp.symm) (observe ν σ e s (sys.R.first.map l)))
    (j : ι) (hj : s < a j) :
    RayPower e (fun x p => size p (u l x)) (i (v j)) (s/a j) ∧
      (letters.letter sys.R.strong sys.R.P j).flow.Fresh (s/a j) ((sys.equations j).speed l) := by
  have hh := Returns.power hν H v letters (sys.R.regular l).continuous (sys.R.row_add l) old
    (fun j => (sys.equations j).row_velocity l) (fun j => sys.centred j l)
    sys.R.strong sys.R.P hs test j hj
  rw [← sys.rows l]
  exact hh

theorem gain
    (test : High (Square μ) (ν.map e.exp.symm) (observe ν σ e s (sys.R.first.map l)))
    (j : ι) (hj : s < a j) :
    RayGain e (fun x p => size p (u l x)) (i (v j)) :=
  ⟨_,div_nonneg hs.le (letters.positive j).le,(div_lt_one (letters.positive j)).mpr hj,
    (sys.power H v letters hν old hs (high_bounded test) j hj).1⟩

end System

end QINilpotent.PaperI.Powers
