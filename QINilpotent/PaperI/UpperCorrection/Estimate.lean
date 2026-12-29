module

public import QINilpotent.PaperI.UpperCorrection.Incoming

/-! The corrected integral admits stationary replacement at the bottom height. Above it the ordinary bound on the integral suffices. -/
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

theorem Slopes.estimate (hf : Boxes μ σ 2 R.f) (hb : 0 < b) (small : b < 1)
    (le : b+b ≤ s) (hd : 2 ≤ d) (lt : b+s < d) :
    High (Square μ) (ν.map e.exp.symm) (atHeight (d-2) (paired (e := e) ν
      (sample σ (adjustedDensity A h β)) (sample_cont σ (D.continuous h)))) := by
  have hc := D.continuous h
  have init := D.initial h m hf (by linarith)
  have inc := D.incoming h hy zero I m le
  rcases hd.eq_or_lt with he|he
  · subst d
    rw [sub_self,atHeight_id]
    exact (inc.tested t law hν I hc init (by linarith) lt).high
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt he lt)
  have line := (inc.raise (le_max_right _ _ |>.trans hr.le)).line I hc init
    (by norm_num) ((le_max_left _ _).trans_lt hr)
  exact (line.strict ν law _ (sub_lt_sub_right hr' 2) _).high

end QINilpotent.PaperI.Upper
