module

public import QINilpotent.PaperI.ThresholdStrips.Law
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! For a probability-preserving action the almost-everywhere continuity of orbits suffices for strong continuity on L². -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

open scoped BoundedContinuousFunction
variable {A : Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {S : Action H (Hilbert μ)}
    {shift : H → A → A} (mp : ∀ g, MeasurePreserving (shift g) μ μ)
    (acts : ∀ g u, ⇑(S.T g u) =ᵐ[μ] u ∘ shift g)
    (cont : ∀ h : H, ∀ᵐ p ∂μ, ContinuousAt (fun g => shift g p) h)

include mp acts

theorem on_continuous (f : A →ᵇ ℝ) (g h : H) :
    let u := BoundedContinuousFunction.toLp 2 μ ℝ f
    ‖S.T g u - S.T h u‖^2 = ∫ p, ‖f (shift g p) - f (shift h p)‖^2 ∂μ := by
  intro u
  have he (k : H) : ⇑(S.T k u) =ᵐ[μ] f ∘ shift k :=
    (acts k u).trans ((mp k).quasiMeasurePreserving.ae_eq_comp
      (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f))
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [he g,he h,Lp.coeFn_sub (S.T g u) (S.T h u)] with p a b c
  rw [real_inner_self_eq_norm_sq,c,Pi.sub_apply,a,b]
  rfl

include cont

theorem on_dense (f : A →ᵇ ℝ) :
    Continuous (fun g => S.T g (BoundedContinuousFunction.toLp 2 μ ℝ f)) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  let F : H → A → ℝ := fun g p => ‖f (shift g p) - f (shift h p)‖^2
  have hm (g) : AEStronglyMeasurable (F g) μ :=
    (((f.continuous.measurable.comp (mp g).measurable).sub
      (f.continuous.measurable.comp (mp h).measurable)).norm.pow_const _).aestronglyMeasurable
  have hb (g p) : ‖F g p‖ ≤ (‖f‖+‖f‖)^2 := by
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))) 2
  have hl : ∀ᵐ p ∂μ, Tendsto (fun g => F g p) (𝓝 h) (𝓝 0) := by
    filter_upwards [cont h] with p hp
    have hc := (((f.continuous.continuousAt.comp hp).tendsto.sub_const
      (f (shift h p))).norm.pow 2)
    simpa [F] using hc
  have he := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := F) (f := fun _ => 0) (fun _ => (‖f‖+‖f‖)^2) (Eventually.of_forall hm)
    (Eventually.of_forall fun g => ae_of_all _ (hb g)) (integrable_const _) hl
  have hh := he.sqrt
  simp only [F,← on_continuous mp acts f,Real.sqrt_sq (norm_nonneg _),
    integral_zero,Real.sqrt_zero] at hh
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hh

theorem strong [NormalSpace A] [μ.WeaklyRegular] : S.Strong := by
  let Φ : Hilbert μ × H → Hilbert μ := fun p => S.T p.2 p.1
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (p := 2) (by simp)
  have hc : Continuous Φ := by
    refine continuous_prod_of_dense_continuous_lipschitzWith Φ 1 hd ?_ fun h => ?_
    · rintro _ ⟨f,rfl⟩
      exact on_dense mp acts cont f
    have he : (fun x => S.T h x) =
        ⇑(Lp.compMeasurePreserving (shift h) (mp h) : Hilbert μ →+ Hilbert μ) :=
      funext fun x => Lp.ext ((acts h x).trans (Lp.coeFn_compMeasurePreserving x (mp h)).symm)
    change LipschitzWith 1 (fun x => S.T h x)
    rw [he]
    exact (Lp.isometry_compMeasurePreserving (mp h)).lipschitzWith
  exact fun x => hc.comp (continuous_const.prodMk continuous_id)

end Threshold.Strips

end QINilpotent.PaperI
