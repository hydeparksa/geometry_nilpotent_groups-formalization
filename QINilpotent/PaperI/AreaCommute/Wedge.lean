module

public import QINilpotent.PaperI.AreaCommute.Left

/-! Weak mixed derivative identity for fields whose translates commute in the two directions. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Y Z : L}
    {f u v x y z u' v' : G → Hilbert μ} {φ : Kernel e}


variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ L]

variable [ν.IsMulRightInvariant] [SFinite ν] (law : smoothLaw e)

include law in
theorem Crosses.wedge (hu : Regular u) (hv : Regular v)
    (hx : Regular x) (hu' : Regular u') (hy : Regular y) (hz : Regular z)
    (du : DAlong e Y u x) (du' : DAlong e Z u u')
    (dv : DAlong e Y v y) (dv' : DAlong e Z v z)
    (hc : Crosses e Y Z v) (φ : Kernel e) :
    pair ν _ (hu.product hy).continuous (testField law univ Z φ) -
      pair ν _ (hu.product hz).continuous (testField law univ Y φ) =
    pair ν _ (hx.product hz).continuous φ - pair ν _ (hu'.product hy).continuous φ := by
  have h₁ := du.transposed ν law hu hz hx φ
  have h₂ := ((dv.fixed_test ν hv hu' hy φ).add
    (dv.fixed_test ν hv hu hy (testField law univ Z φ))).neg
  have hd := h₁.unique (h₂.congr_of_eventuallyEq <| Eventually.of_forall fun t => by
    have vr := hv.comp (move_cont e Y t)
    have zr := hz.comp (move_cont e Y t)
    have dr := du'.sum_product hu vr hu' zr (hc.translated dv' t)
    have he := by_parts law ν (hu.product vr).continuous
      ((hu'.product vr).add (hu.product zr)).continuous Z dr φ
    rw [pair_apply] at he
    simp only [smul_add] at he
    rw [integral_add (pair_int ν _ (hu'.product vr).continuous φ)
      (pair_int ν _ (hu.product zr).continuous φ)] at he
    exact (eq_sub_of_add_eq' he).trans (by rw [neg_add,sub_eq_add_neg,add_comm]; rfl))
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    have ht := neg_injective hd
    rw [add_comm,ht,add_comm])

end QINilpotent.PaperI.Areas
