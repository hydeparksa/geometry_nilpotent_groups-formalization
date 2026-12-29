module

public import QINilpotent.PaperI.HessianSlow.Remainder

/-! At height 3 − 5ε/2 the whole expression inside the last derivative of the Hessian is negligible. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U}
variable {f g h : G → Ω → ℝ} [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] {σ : DyadicLaw G} {a b d : ℝ}
variable [IsTopologicalGroup G] [SFinite ν] [ν.IsMulRightInvariant]
variable [IsProbabilityMeasure μ] [MeasurableSpace L] (ρ : Measure L)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} (H : Stratified e δ i c)
    [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ρ]
    (I : Letter e σ S X a) (J : Letter e σ S Y b)
variable {D E : Submodule ℝ U} {ε : ℝ} {y : U}
    [FiniteDimensional ℝ U] (s : Slow R σ D E ε) (hI : Equations R e X A)
    (hJ : Equations R e Y B)

namespace Slow

include H s I hI

theorem error_high (ha : a ≤ 1) :
    High (Square μ) ρ (observe ν σ e (3-5*ε/2-a) hI.error) := by
  let f := R.first
  let g := f.map (outside D)
  let v := hI.vary
  have u := (f.triple f g T).div 3
  have w := (((v.triple f g T).add (f.triple v g T)).add
    (f.triple f (v.map (outside D)) T)).div 3
  have j := hI.diff.triple hI.diff (hI.diff.map (outside D)) T
  exact high_by_parts ν ρ H I u w hI.error (fun x => rate_div (j.scalar x) 3)
    ((s.raw.triple s.raw s.off T).div 3) (by linarith [s.pos])
    (s.error_cost hI) (by linarith [s.pos])

end Slow

end QINilpotent.PaperI.Powers
