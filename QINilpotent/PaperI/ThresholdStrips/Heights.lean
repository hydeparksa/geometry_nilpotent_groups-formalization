module

public import QINilpotent.PaperI.ThresholdStrips.Preserve

/-! On a constant-height part of the base the restricted suspension law is a product. Relative height is uniform there. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Roof
variable {A : Type} [MeasurableSpace A] {μ : Measure A} (D : Roof μ)

theorem scale (b : ℝ) (hb : 0 < b) :
    MeasurePreserving (fun t => t / b) (volume.restrict (Ico 0 b))
      (ENNReal.ofReal b • volume.restrict (Ico (0:ℝ) 1)) := by
  have hm : MeasurePreserving (fun t => t/b) volume (ENNReal.ofReal b • volume) := by
    refine ⟨by fun_prop,?_⟩
    simp_rw [div_eq_mul_inv]
    rw [Real.map_volume_mul_right (inv_ne_zero hb.ne'),inv_inv,abs_of_pos hb]
  have h := hm.restrict_preimage (s := Ico 0 1) measurableSet_Ico
  have eq : (fun t => t/b) ⁻¹' (Ico 0 1) = Ico 0 b := by
    ext x
    simp [div_lt_iff₀ hb,le_div_iff₀ hb]
  rwa [Measure.restrict_smul,eq] at h

variable [IsProbabilityMeasure μ]

theorem raw_height {s : Set A} (hs : MeasurableSet s) {b : ℝ} (hb : 0 < b)
    (eq : ∀ a ∈ s, D.r a = b) :
    MeasurePreserving (fun q : D.cell => q.val.2/b) (D.raw.restrict {q | q.val.1 ∈ s})
      (μ s • ENNReal.ofReal b • volume.restrict (Ico (0:ℝ) 1)) := by
  have e : Prod.fst ⁻¹' s ∩ D.cell = s ×ˢ Ico 0 b := by
    ext p
    change p.1 ∈ s ∧ p.2 ∈ Ico 0 (D.r p.1) ↔ _
    by_cases h : p.1 ∈ s
    · simp [eq _ h,h]
    simp [h]
  have h := D.proj.restrict_preimage (measurable_fst hs)
  rw [Measure.restrict_restrict (measurable_fst hs),e,← Measure.prod_restrict] at h
  have hp : MeasurePreserving Prod.snd ((μ.restrict s).prod (volume.restrict (Ico 0 b)))
      (μ s • volume.restrict (Ico 0 b)) :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,Measure.restrict_apply_univ]⟩
  exact ((scale b hb).smul_measure (μ s)).comp (hp.comp h)

omit [IsProbabilityMeasure μ] in
theorem ae_positive : ∀ᵐ q ∂D.raw, 0 < q.val.2 := by
  have h : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
  have h' : ∀ᵐ p ∂μ.prod (volume : Measure ℝ), p.2 ≠ 0 :=
    quasiMeasurePreserving_snd.ae h
  filter_upwards [D.proj.quasiMeasurePreserving.ae (ae_restrict_of_ae h')] with q hq
  exact lt_of_le_of_ne q.property.1 (Ne.symm hq)

end Roof

end Threshold.Strips

end QINilpotent.PaperI
