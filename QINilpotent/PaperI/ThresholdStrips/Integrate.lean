module

public import QINilpotent.PaperI.ThresholdStrips.Product

/-! Conditional on type, the marginal phase and relative height have independent uniform laws. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Stack
variable {R : ℕ → ℝ} (P : Stack R)

theorem rectangle (i : ℕ) :
    MeasurePreserving
      (fun p : P.Ω => (Phase.read R i p.1,P.y p / R i))
      (P.measure.restrict {p | P.k p = i})
      ((ENNReal.ofReal Phase.turn⁻¹ • volume.restrict (Ico 0 Phase.turn)).prod
        (ENNReal.ofReal (P.W.C * weight R i) • volume.restrict (Ico (0:ℝ) 1))) := by
  have h := (Phase.read_law R i (P.ge i)).prod (P.cond i)
  have he : {p : P.Ω | P.k p = i} = univ ×ˢ {q : P.B | P.kind q = i} :=
    Set.ext fun p => ⟨fun hp => ⟨mem_univ _,hp⟩,fun hp => hp.2⟩
  rw [measure,he,← Measure.prod_restrict,Measure.restrict_univ,
    Measure.restrict_congr_set (μ := volume) (Ico_ae_eq_Ioc (a := 0) (b := Phase.turn))]
  exact h

theorem integrate (i : ℕ) (f : Plane → ℝ) (hf : Continuous f) :
    (∫ p in {p | P.k p = i}, f (P.x p,P.y p / R i) ∂P.measure) =
      P.W.C * weight R i * ∫ s in Ico (0:ℝ) 1,
        Phase.turn⁻¹ * ∫ t in Ico 0 Phase.turn, f (t,s) := by
  let T := Phase.turn
  have ht := Phase.turn_pos.out
  have hh : Integrable f ((volume.restrict (Ico 0 T)).prod (volume.restrict (Ico (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set
      (hf.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc :
          IsCompact (Icc 0 T ×ˢ Icc (0:ℝ) 1)))
    exact prod_mono Ico_subset_Icc_self Ico_subset_Icc_self
  have hw := (mul_pos P.W.hC (weight_pos P.ge i)).le
  have he : (∫ p in {p | P.k p = i}, f (P.x p,P.y p / R i) ∂P.measure) =
      ∫ p in {p | P.k p = i}, f (Phase.read R i p.1,P.y p / R i) ∂P.measure := by
    refine setIntegral_congr_fun (measurableSet_eq_fun P.k_measurable measurable_const)
      fun p hp => ?_
    rw [x,show P.k p = i from hp]
  rw [he,← integral_map (P.rectangle i).measurable.aemeasurable hf.aestronglyMeasurable,
    (P.rectangle i).map_eq,Measure.prod_smul_right,Measure.prod_smul_left,
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hw,
    ENNReal.toReal_ofReal (inv_pos.mpr ht).le,smul_eq_mul,smul_eq_mul,
    integral_prod_symm f hh,integral_const_mul]

end Stack

end Threshold.Strips

end QINilpotent.PaperI
