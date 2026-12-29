module

public import QINilpotent.PaperI.TraceCloser.Schedule

/-! The same estimates on pairs control the marked quadratic, the two-box defect and the endpoint cubics. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable {t₀ : ℝ} {z : Schedule t₀}

structure CloseCosts (σ : DyadicLaw G) (R : Potential S T) (B : Submodule ℝ U)
    {t₀ : ℝ} (z : Schedule t₀) : Prop where
  le : radical T ≤ B
  common : OnBox σ R T.common.dualAnnihilator z.p
  regular : OnBox σ R (radical T).dualAnnihilator z.t
  mixed : OnBox σ R (Traces.mixed T B) z.h

namespace CloseCosts
variable [FiniteDimensional ℝ U] (m : CloseCosts σ R B z) (hx : x ∈ B)
include m hx

theorem marked :
    ∃ r < z.c, ordered T x ∈ products σ R r := by
  let r := max (z.p+z.h) (z.t+z.p)
  have he := (Submodule.dualAnnihilator_anti
    (T.common_le_first.trans (first_le_radical T)))
  have left := m.common.sub (sup_le (common_outer (B := B)) he)
  exact ⟨r,max_lt z.low z.high,one_sided m.le hx
    (left.product m.mixed (le_max_left _ _))
    (m.regular.product (m.common.sub common_third) (le_max_right _ _))⟩

theorem pair : T.T x ∈ products σ R z.c :=
  time_pairs m.le hx m.regular m.mixed m.common
    (by linarith [z.low]) (by linarith [z.high])

end CloseCosts

end QINilpotent.PaperI.Traces
