module

public import QINilpotent.PaperI.AreaCurl.Pair
public import QINilpotent.PaperI.AreaCurl.Potential
public import QINilpotent.PaperI.LoopEquations.Error

/-! Isolating the second-order reader on the long letter. All horizontal deterministic rows, including the hidden ones, are handled by the vertical derivative estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {H : Stratified e δ i c} {σ : DyadicLaw G} [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsHaarMeasure ν] [MeasurableSpace L]
    {Y Z : L} {s d : ℝ} {F K F' K' : G → Ω → ℝ}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U} {a : ℝ}

open Loops
variable [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] [SFinite ν]
    [IsInvInvariant ν] [ν.IsMulRightInvariant] [BorelSpace L]
    [IsAddHaarMeasure (ν.map e.exp.symm)]
    (I : Letter e σ S Y a) (J : Letter e σ S Z (2*s))
    (hY : Equations R e Y A) (hZ : Equations R e Z B)
    {b q : ℝ} (t : Shrinks σ e b q)
    {ι : Type*} [Fintype ι] (r : Coordinates T ι)
    {τ : U →ₗ[ℝ] Dual ℝ U} {l m : Dual ℝ U}

include I J hY hZ t in
set_option maxHeartbeats 800000 in
theorem CriticalPair.isolate [FiniteDimensional ℝ U]
    (k : CriticalPair H ν σ Y Z s (a-s) R A B)
    (comm : ∀ n, Crosses e Y Z (sample σ R.third.field n))
    (hs : 0 ≤ s) (ha : s ≤ a) (zero : B.i = 0)
    (j : SplitLinear μ T A l τ) (u : SplitLinear μ T B m τ)
    (main : Paid e ν σ μ s (R.main A.i)) (other : Paid e ν σ μ (a-s) (R.main B.i))
    (first : Paid e ν σ μ s (density r R A))
    (second : Paid e ν σ μ (a-s) (density r R B)) :
    High (Square μ) (ν.map e.exp.symm)
      (D (stratifiedLaw H) Y (atHeight (a-s) (R.source e ν σ m))) := by
  have hc := (main.add first).add (R.shift_paid t (stratifiedLaw H) inferInstance hY.fixed hs)
  have hd := (other.add second).add
    (R.shift_paid t (stratifiedLaw H) inferInstance hZ.fixed (sub_nonneg.mpr ha))
  have ha := ((k.area τ).mul (1/2)).add (k.row (τ.flip A.i + l))
  have he := (Curl.third (H := H) (ν := ν) I J hY hZ comm).sub (ha.add (.of_paid hc hd))
  suffices hh : Curl H ν σ μ Y Z s (a-s) (fun _ _ => 0) (fun g ω => m (R.f g ω)) from
    hh.recover (R.regular m).continuous (R.row_ae m)
  refine he.congr ?_ ?_
  · intro g
    filter_upwards [(R.P.mp g).quasiMeasurePreserving.ae (j.expand r)] with ω hj
    simp only [Potential.error,Loops.density,hj,LinearMap.add_apply,LinearMap.flip_apply]
    ring
  intro g
  filter_upwards [(R.P.mp g).quasiMeasurePreserving.ae (u.expand r)] with ω hu
  simp only [Potential.error,Loops.density,hu,zero,map_zero]
  ring

end QINilpotent.PaperI.Areas
