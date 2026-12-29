module

public import QINilpotent.PaperI.LoopRows.Shift

/-! Both comparison increments vanish at the identity, by their increment laws on the group of letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

variable (R : Potential S T)

omit [FiniteDimensional ℝ U] [IsProbabilityMeasure μ] in
theorem row_one (l : Dual ℝ U) : R.row l 1 = 0 := by
  have he := R.row_add l 1 1
  rw [one_mul,S.one] at he
  exact (add_left_cancel ((add_zero _).trans he)).symm

omit [IsProbabilityMeasure μ] in
theorem first_one : R.f 1 =ᵐ[μ] 0 := by
  let c := finBasis ℝ U
  have h (i) : (fun ω => c.coord i (R.f 1 ω)) =ᵐ[μ] 0 := by
    refine (R.row_ae (c.coord i) 1).symm.trans ?_
    rw [row_one]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [ae_all_iff.mpr h] with ω hw
  refine c.repr.injective (Finsupp.ext (fun i => ?_))
  rw [Pi.zero_apply,map_zero,zero_apply]
  exact hw i

omit [IsProbabilityMeasure μ] in
theorem second_one (x : U) : (R.second x).field 1 = 0 := by
  have eq := shifted_ae R.P ((R.second x).ae 1) 1
  rw [S.one] at eq
  apply Lp.ext
  filter_upwards [eq,R.rebase x 1 1,first_one R,Lp.coeFn_zero ℝ 2 μ] with ω he hr h0 hz
  simp only [one_mul,h0,Pi.zero_apply,map_zero,LinearMap.zero_apply,add_zero] at hr
  rw [he,hz,Pi.zero_apply]
  exact (add_left_cancel ((add_zero _).trans hr)).symm

end QINilpotent.PaperI.Loops
