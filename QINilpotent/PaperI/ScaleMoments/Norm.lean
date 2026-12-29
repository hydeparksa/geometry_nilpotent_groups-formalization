module

public import QINilpotent.PaperI.ScaleMoments.Holder

/-! Norms of linear images, products, constants and changes of sample point. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : Ω → E} {h : Ω → F} {p : ℝ≥0∞}

theorem lp_ae (p : ℝ≥0∞) (eq : f =ᵐ[μ] g) : lpNorm f p μ = lpNorm g p μ :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae eq)

theorem lp_const [IsProbabilityMeasure μ] (hp : 1 ≤ p) (x : E) :
    lpNorm (fun _ => x) p μ = ‖x‖ := by
  rw [lpNorm_const (ne_of_gt (one_pos.trans_le hp)) (NeZero.ne μ)]
  simp

theorem HasMoments.shift {σ : Ω → Ω} (m : HasMoments μ f) (hσ : MeasurePreserving σ μ μ) :
    HasMoments μ (fun ω => f (σ ω)) := fun p hp => (m p hp).comp_measurePreserving hσ

theorem lp_shift (p : ℝ≥0∞) {σ : Ω → Ω} (m : HasMoments μ f) (hσ : MeasurePreserving σ μ μ) :
    lpNorm (fun ω => f (σ ω)) p μ = lpNorm f p μ :=
  congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving m.meas hσ)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem lp_scalar (p : ℝ≥0∞) (c : ℝ) (f : Ω → E) :
    lpNorm (fun ω => c • f ω) p μ = |c| * lpNorm f p μ :=
  lpNorm_const_smul _ _ _

theorem HasMoments.clm (m : HasMoments μ f) (A : E →L[ℝ] F) :
    HasMoments μ (fun ω => A (f ω)) := fun p hp => (m p hp).continuousLinearMap_comp A

theorem lp_clm (m : HasMoments μ f) (A : E →L[ℝ] F) (hp : p ≠ ∞) :
    lpNorm (fun ω => A (f ω)) p μ ≤ ‖A‖ * lpNorm f p μ := by
  have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (m.clm A).meas
    (Eventually.of_forall fun ω => A.le_opNorm (f ω)) p
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (m p hp).eLpNorm_ne_top) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg A)] at ht
  exact ht

theorem HasMoments.linear [FiniteDimensional ℝ E] (m : HasMoments μ f) (A : E →ₗ[ℝ] F) :
    HasMoments μ (fun ω => A (f ω)) := m.clm A.toContinuousLinearMap

theorem HasMoments.pair (m : HasMoments μ f) (n : HasMoments μ h) :
    HasMoments μ (fun ω => (f ω,h ω)) := by
  simpa only [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
    add_zero,zero_add] using (m.clm (ContinuousLinearMap.inl ℝ E F)).add
      (n.clm (ContinuousLinearMap.inr ℝ E F))

end QINilpotent.PaperI.Scaling
