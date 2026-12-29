module

public import QINilpotent.PaperI.HessianSlow.Mixed

/-! Both pure squares satisfy the strict weak estimate, at different letter lengths. -/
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

include H s hI

theorem long_square (I₁ : Letter e σ S X 1) (hy : A.i ∈ D) :
    High (Square μ) ρ
      (Estimates.D (stratifiedLaw H) X (Estimates.D (stratifiedLaw H) X
        (observe ν σ e (3-5*ε/2) R.third))) := by
  have hh := s.mixed ν ρ H I₁ hI hI I₁ hy le_rfl
  have hl := (s.long_lead hy).high ν ρ (e := e) (R.first.map (lead T A.i A.i))
    (d := 3-5*ε/2-1-1) (by linarith [s.pos])
  simpa only [add_sub_cancel_right] using hh.sub (squareCosts μ) hl

theorem short_square (I₀ : Letter e σ S X (1-ε)) :
    High (Square μ) ρ
      (Estimates.D (stratifiedLaw H) X (Estimates.D (stratifiedLaw H) X
        (observe ν σ e (3-5*ε/2) R.third))) := by
  rw [hessian ν σ (stratifiedLaw H) I₀ I₀ hI hI]
  exact ((s.short_interior hI A.i).high ν ρ _ (by linarith [s.pos])).add (squareCosts μ)
    ((s.error_high ν ρ H I₀ hI (by linarith [s.pos])).derivative (squareCosts μ) H X)

end Slow

end QINilpotent.PaperI.Powers
