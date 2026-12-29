module

public import QINilpotent.PaperI.HessianSlow.Interior

/-! With a long first letter, the mixed Hessian is the negative of its leading row, up to a high square estimate. -/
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

include H s J hJ

theorem long_interior (hy : y ∈ D) (hb : b ≤ 1) :
    High (Square μ) ρ (observe ν σ e (3-5*ε/2-1-b) (hJ.interior y) +
      observe ν σ e (3-5*ε/2-1-b) (R.first.map (lead T y B.i))) := by
  let f := R.first
  let v := hJ.vary
  have u := f.triple f (.fixed y) T
  have w := ((v.triple f (.fixed y) T).add (f.triple v (.fixed y) T)).add
    (f.triple f (.fixed 0) T)
  have q : Boxes μ σ (1+(1-5*ε)+0) (fun x ω => T.T (R.f x ω) (R.f x ω) y) :=
    (s.raw.triple s.off (.fixed y) T).congr fun _ =>
      Eventually.of_forall fun _ => (off_middle s.last hy _ _).symm
  have j := hJ.diff.triple hJ.diff (.fixed y) T
  rw [← observe_add ν σ e _ _ _
    ((hJ.interior y).add (R.first.map (lead T y B.i))) (fun _ => ae_eq_refl _)]
  exact high_by_parts ν ρ H J u w _ j.scalar q (by linarith [s.pos])
    (s.long_remainder hJ hy) (by linarith [s.pos])

variable (I₁ : Letter e σ S X 1)

include I₁ hI in
theorem mixed (hy : A.i ∈ D) (hb : b ≤ 1) :
    High (Square μ) ρ
      (Estimates.D (stratifiedLaw H) Y (Estimates.D (stratifiedLaw H) X
        (observe ν σ e (3-5*ε/2) R.third)) +
          observe ν σ e (3-5*ε/2-1-b) (R.first.map (lead T A.i B.i))) := by
  rw [hessian ν σ (stratifiedLaw H) I₁ J hI hJ,add_right_comm]
  exact (s.long_interior ν ρ H J hJ hy hb).add (squareCosts μ)
    ((s.error_high ν ρ H I₁ hI le_rfl).derivative (squareCosts μ) H Y)

end Slow

end QINilpotent.PaperI.Powers
