module

public import QINilpotent.PaperI.LoopKappa.Mark
public import QINilpotent.PaperI.LoopEquations.Spatial

/-! The derivative of the second coordinate on its own reader arm. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

namespace Kappa
variable {σ : DyadicLaw G} {w h a u : ℝ} {f : Flag.Frame T ι} {i : ι}
    (z : Range f i h w a u)
    (m : Measured σ R (Coordinates.frame f) (half f))
    (hf : Boxes μ σ (max (1/2) a) R.f)
    (I : Letter e σ S X a) (E : Equations R e X A) (hi : A.i = f.e i)
    (J : Letter e σ S Y 1) (F : Equations R e Y B) (hj : B.i = 0)
    {y : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include z m hf I E hi law in
omit [IsInvInvariant ν] [FiniteDimensional ℝ L] [BorelSpace L] in
theorem derivative :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law X (observe ν σ e u (R.second (f.e i)))) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt
    ((le_max_right _ _).trans_lt z.raw) z.pair)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hb
  have hn := (by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_left (1/2) a)
  have he := unmarked_high I E (f.e i) ν (ν.map e.exp.symm) law m hf hn z.positive ha hb'
    (fun j k hk => (pair_left f i j k hk).trans hb.le)
  rw [second_observation I E _ ν law,hi]
  apply he.add (squareCosts μ)
  exact ((mark m i).weak ν (e := e) (sample_cont σ (R.regular _).continuous)
    |>.strict _ z.mark).high

end Kappa

end QINilpotent.PaperI.Loops
