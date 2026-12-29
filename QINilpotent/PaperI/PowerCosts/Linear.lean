module

public import QINilpotent.PaperI.PowerCosts.Affine

/-! The affine and stationary estimates control the two terms with at most one increment, in the unmeasured equation. -/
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
    (sys : System S e (fun j => i (v j)) x T u)
    (list : Letters σ e (fun j => i (v j)) a)
    {d d' : ℝ} (hd : 0 < d) (le : ∀ j, a j ≤ d)
    (box : ∀ l, BoxCost d (sample σ (sys.R.row l)))

include H hν list hd le box

theorem System.linear_paid [Fintype κ] (b : Basis κ ℝ U) (j : ι) :
    Paid e ν σ μ d (fun g ω => (sys.B j).c (sys.R.P.shift g ω) +
      (sys.B j).l (sys.R.P.shift g ω) (sys.R.f g ω)) := by
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  have E := sys.equations j
  have a := sys.R.shift_paid sh (stratifiedLaw H) hν E.fixed hd.le
  have bnd (k : κ) := sys.affine_paid H v hν list hd le box (b.coord k) (E.linear (b k))
  refine (a.add (Paid.all bnd)).congr fun g ω => ?_
  congr 1
  let L := (sys.B j).l (sys.R.P.shift g ω)
  let y := sys.R.f g ω
  exact (by simpa only [_root_.map_sum,map_smul,smul_eq_mul,Basis.coord_apply]
    using congrArg L (b.sum_repr y))

end QINilpotent.PaperI.Powers
