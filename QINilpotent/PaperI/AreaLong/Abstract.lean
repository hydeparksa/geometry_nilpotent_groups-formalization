module

public import QINilpotent.PaperI.AreaLong.Incoming

/-! The long-letter estimate on a comparison system. Only the two measured families need improved box powers. -/
@[expose] public section
namespace QINilpotent.PaperI.Exterior.Long
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers Loops
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Ordered.Diagonal T ι)
    {s a b : ℝ}


variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y Z : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B B' : Coefficients Ω U} {σ : DyadicLaw G}
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    {y z : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
variable [IsTopologicalGroup G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) (v : Basis Bool ℝ V) (l : Letters σ e
      (fun j => i (v j)) (fun j => cond j (2*s) a))
    (hY : Equations R e (i (v false)) B) (hZ : Equations R e (i (v true)) B')

include H l hY hZ

omit [FiniteDimensional ℝ U] in
theorem rough_box (hs : 3 < s) (ha : a = s + 1) : Boxes μ σ (2*s) R.f := by
  refine Boxes.of_rows R.first (by linarith) fun f =>
    initial_cost H v l R.P R.strong (R.row_add f) (α := fun j =>
      cond j (hZ.speed f) (hY.speed f)) ?_ ?_ ?_
  · rintro (_|_)
    · exact hY.row_velocity f
    exact hZ.row_velocity f
  · rintro (_|_)
    · exact hY.speed_poly f
    exact hZ.speed_poly f
  rintro (_|_)
  · change a ≤ _
    linarith
  exact le_rfl

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [SFinite ν] [IsInvInvariant ν] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] [IsAddHaarMeasure (ν.map e.exp.symm)]

set_option maxHeartbeats 800000 in
theorem finish (hs : 3 < s) (ha : a = s + 1) (j : ι) (mark : B.i = A.s j) (zero : B'.i = 0)
    (hy : SplitLinear μ T B y τ) (hz : SplitLinear μ T B' z τ)
    (k : CriticalPair H ν σ (i (v false)) (i (v true)) s (a-s) R B B')
    (comm : ∀ n, Crosses e (i (v false)) (i (v true)) (sample σ R.third.field n))
    (m : Loops.Measured σ R A.coordinates (weight s))
    (passive : ∀ x ∈ T.first, ∀ g, R.k x g =ᵐ[μ] 0)
    (second : ∀ j, RayPower e (fun x p => size p ((R.second (A.e j)).field x)) (i (v true))
      (secondCost s / (2*s))) :
    High (Square μ) (ν.map e.exp.symm)
      (D (stratifiedLaw H) (i (v false)) (atHeight 1 (R.source e ν σ z))) := by
  obtain ⟨_,_,t⟩ := l.shrinks H v
  have I : Letter e σ S (i (v false)) a := l.letter R.strong R.P false
  have J : Letter e σ S (i (v true)) (2*s) := l.letter R.strong R.P true
  have hf := rough_box H v l hY hZ hs ha
  have hc := horizontal_paid (ν := ν) A (stratifiedLaw H) m hf hs ha I hY hy
  have hd := vertical_paid A (stratifiedLaw H) m hf hs ha J hZ hz zero second (ν := ν)
  rw [show (1:ℝ) = a-s by linarith]
  refine k.isolate I J hY hZ t A.coordinates comm (by linarith) (by linarith)
    zero hy hz ?_ ?_ hc hd
  · rw [mark]
    exact main_paid A passive m hs j
  rw [zero]
  exact other_paid passive

end QINilpotent.PaperI.Exterior.Long
