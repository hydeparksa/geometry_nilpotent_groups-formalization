module

public import QINilpotent.PaperII.Volume.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Any left Haar measure on the group has constant density in the
exponential chart. Inversion is negation there, giving right invariance
as well. The normalisation of Haar measure is immaterial. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    (e : ExpChart G L) (D : Dilations G)
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace L] [BorelSpace L]

include D in
theorem haar_exp (h : ContDiff ℝ ∞ e.product) (ν : Measure L) [IsAddHaarMeasure ν] :
    IsHaarMeasure (ν.map e.exp) where
  toIsOpenPosMeasure := e.exp.continuous.isOpenPosMeasure_map e.exp.surjective
  toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map ν e.exp
  map_mul_left_eq_self g := by
    obtain ⟨x,rfl⟩ := e.exp.surjective g
    rw [map_map (show Measurable (fun z => e.exp x * z) from
      (continuous_const.mul continuous_id').measurable) e.exp.measurable]
    calc
      _ = (ν.map (fun y => e.product (x,y))).map e.exp := by
        have ct : Continuous (fun y => e.product (x,y)) :=
          h.continuous.comp (continuous_const.prodMk continuous_id)
        rw [map_map e.exp.measurable ct.measurable]
        congr 1
        ext y
        simp [ExpChart.product]
      _ = _ := by rw [map_left e D ν h x]

variable (μ : Measure G) [IsHaarMeasure μ]
include D in
theorem haar_log (h : ContDiff ℝ ∞ e.product) : IsAddHaarMeasure (μ.map e.exp.symm) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let ν : Measure L := addHaar
  have := haar_exp e D h ν
  let a := haarScalarFactor μ (ν.map e.exp)
  have ha : 0 < a := haarScalarFactor_pos_of_isHaarMeasure _ _
  have eq : μ = (a : ENNReal) • ν.map e.exp := isMulLeftInvariant_eq_smul _ _
  rw [eq,Measure.map_smul _ e.exp.symm.measurable.aemeasurable,map_map e.exp.symm.measurable
    e.exp.measurable,Homeomorph.symm_comp_self,Measure.map_id]
  exact IsAddHaarMeasure.smul ν (ENNReal.coe_ne_zero.mpr ha.ne') ENNReal.coe_ne_top

include D in
theorem haar_inv (h : ContDiff ℝ ∞ e.product) : IsInvInvariant μ := by
  have := haar_log e D μ h
  have eq := congrArg (fun ν : Measure L => ν.map e.exp)
    (map_neg_eq_self (μ.map e.exp.symm))
  rw [map_map e.exp.measurable measurable_neg,
    map_map (e.exp.measurable.comp measurable_neg) e.exp.symm.measurable,
    map_map e.exp.measurable e.exp.symm.measurable,Homeomorph.self_comp_symm,Measure.map_id] at eq
  have rel : (e.exp ∘ Neg.neg) ∘ e.exp.symm = Inv.inv := by
    ext x
    simp [exp_neg]
  rw [rel] at eq
  exact ⟨eq⟩

include D in
theorem haar_right (h : ContDiff ℝ ∞ e.product) : IsMulRightInvariant μ := by
  have := haar_inv e D μ h
  rw [← inv_eq_self μ]
  exact Measure.inv.instIsMulRightInvariant

end QINilpotent.PaperII.Weak
