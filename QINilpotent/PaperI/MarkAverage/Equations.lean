module

public import QINilpotent.PaperI.MarkAverage.Fields

/-! The two gauge identities for the first fluctuation and the second mean. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H N V Z : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {l : ExpChart N H} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
namespace Change
variable (D : Change e S l) (O : Ordinary l V Z) (hS : Stationary S)

include hS

omit [FiniteDimensional ℝ Z] in
theorem unchanged (a : L) : O.p (D.A a) = O.p (mean μ (D.θ a)) :=
  O.mean_first (D.gauged a) (hS.D_zero (D.log_deriv a))

omit [FiniteDimensional ℝ Z] in
theorem first (a : L) :
    D.transformed O a = D.original O a + push O.p (D.d a) := by
  have ht := O.first (D.gauged a)
  have he : O.p (mean μ (D.ψ a)) = O.p (mean μ (D.θ a)) := by
    have hh := hS.D_zero (D.log_deriv a)
    rw [← mean_push,ht,map_add,mean_push,mean_push,hh,map_zero,add_zero]
  change push O.p (fluct (D.ψ a)) = push O.p (fluct (D.θ a)) + _
  rw [push_fluct,push_fluct,ht,he]
  abel

theorem second (hc : O.p (mean μ D.b) = 0) (a : L) :
    O.q (D.A a) - D.B O a =
      -pair O.γ (push O.p D.b) (D.original O a) -
        (1/2 : ℝ) • pair O.γ (push O.p D.b) (push O.p (D.d a)) := by
  refine O.change (D.gauged a) (hS.D_zero (D.log_deriv a)) hc
    (a := O.p (mean μ (D.θ a))) ?_
  change push O.p (D.θ a) = _ + push O.p (fluct (D.θ a))
  rw [push_fluct,add_sub_cancel]

end Change

end QINilpotent.PaperI.Mark
