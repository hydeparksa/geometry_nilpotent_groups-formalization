module

public import QINilpotent.PaperII.ShortSweep.Basic

/-! Choose a family with maximal directional span. An extra parameter then differentiates inside the same span, so irreducibility makes it full. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup NormedSpace
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {B : V → Submodule ℝ E} {x : V} {f : E →L[ℝ] ℝ} {X : V →L[ℝ] V} {Y : E →L[ℝ] E}
namespace Sweep

def spaceOf (a : Sweep B x f) := Submodule.span ℝ (range a.v)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem mem (a : Sweep B x f) (s : a.S) : a.v s ∈ a.spaceOf :=
  Submodule.subset_span (mem_range_self s)

omit [FiniteDimensional ℝ E] in
theorem maximal (k : ∀ z ∈ B x, f z = 0) :
    ∃ a : Sweep B x f, ∀ b : Sweep B x f, finrank ℝ b.spaceOf ≤ finrank ℝ a.spaceOf := by
  classical
  let P (n : ℕ) := ∃ b : Sweep B x f, finrank ℝ b.spaceOf = n
  obtain ⟨a,t⟩ := Nat.findGreatest_spec (P := P)
    (Submodule.finrank_le (initial k).spaceOf) ⟨_,rfl⟩
  refine ⟨a,fun b => ?_⟩
  rw [t]
  exact Nat.le_findGreatest (Submodule.finrank_le b.spaceOf) ⟨b,rfl⟩

theorem spanning (p : Irreducible B) (n : x ≠ 0) (k : ∀ z ∈ B x, f z = 0) :
    ∃ a : Sweep B x f, Submodule.span ℝ (range a.v) = ⊤ := by
  obtain ⟨a,b⟩ := maximal k
  refine ⟨a,p a.spaceOf ?_ ?_⟩
  · have d := a.mem 0
    rw [a.first] at d
    exact fun e => n ((Submodule.mem_bot ℝ).mp (e.le d))
  intro X Y c
  have t : a.spaceOf = (a.extend c).spaceOf := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) (b _)
    rintro _ ⟨s,rfl⟩
    have u := (a.extend c).mem (s,0)
    change flow X 0 (a.v s) ∈ _ at u
    rwa [flow_zero] at u
  change a.spaceOf ≤ a.spaceOf.comap X.toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  change X (a.v s) ∈ a.spaceOf
  rw [t]
  have u := flow_vector X 0 (a.v s)
  rw [flow_zero] at u
  exact deriv_mem u (.of_forall fun r => (a.extend c).mem (s,r))

end Sweep

end QINilpotent.PaperII.ShortDirectional
