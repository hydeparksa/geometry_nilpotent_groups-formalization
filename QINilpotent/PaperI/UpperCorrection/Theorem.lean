module

public import QINilpotent.PaperI.UpperCorrection.Pair
public import QINilpotent.PaperI.UpperCorrection.Estimate

/-! After testing, the correction is precisely the sum of the random multiples of the active first rows. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Loops

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {A : Diagonal T ι}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B : Coefficients Ω U} {β : ι → Hilbert μ} {s : ℝ}
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ U]
variable (h : Equations R e Y B) (hy : B.i ∈ T.common)
    (zero : ∀ x ∈ T.first, ∀ g, R.k x g =ᵐ[μ] 0)
variable (D : Slopes R A e Y s β)
include D
variable {σ : DyadicLaw G} {b : ℝ} (I : Letter e σ S Y 2)
    (m : Measured σ R A.coordinates (fun _ => b))
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q d : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include hy zero m I t law hν

theorem Slopes.high (hf : Boxes μ σ 2 R.f) (hb : 0 < b) (small : b < 1)
    (le : b+b ≤ s) (hd : 2 ≤ d) (lt : b+s < d)
    (mx : ∀ j, Moments (R.source e ν σ (A.x j))) :
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e (d-2) (density_varies A.coordinates h) -
        combine D.poly (fun j => (mx j).height (d-2))) := by
  have E := D.estimate h hy zero I m t law hν hf hb small le hd lt
  have eq := paired_sub (e := e) (ν := ν) (sample_cont σ (density_varies A.coordinates h).continuous)
    (sample_cont σ D.regular.continuous)
  rw [← D.pair mx,observe,← atHeight_sub,← eq]
  exact E

end QINilpotent.PaperI.Upper
