module

public import QINilpotent.PaperI.BoxGap.Estimate

/-! The constant in the estimate on a compact box is uniform over all based limits and the aspect ratio. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {D : Dilations G} (P : Horizontal e D V)
variable [Fintype ι] [FiniteDimensional ℝ V]
    {F : G → V} {A : V ≃ₗ[ℝ] V} {K : ℝ} {d t : ℝ}

theorem model_bound (hk : 0 ≤ K) (h : Gap f d) (gen : generates P)
    (L₀ : ℝ≥0) {Q : Set G} (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : G → V} {A : V ≃ₗ[ℝ] V},
      Model f P K F A → LipschitzWith L₀ F → F 1 = 0 →
      ∀ t : ℝ, 1 ≤ t → ∀ T : G →* G, (∀ v, T (P.lift v) = P.lift (stretch f 1 t v)) →
        ∀ w ∈ Q, ‖normalBox f T t F w - targetBlock f A (P.p w)‖ ≤ C * t^(-d) := by
  let c (w : G) := ‖(clean f).toContinuousLinearMap‖ *
    ((L₀:ℝ) * dist w 1 + K * ‖P.p w‖ + pieceBound f ^ 2 * K * ‖P.p w‖)
  have hc : Continuous c := continuous_const.mul
    (((continuous_const.mul (continuous_id.dist continuous_const)).add
      (continuous_const.mul P.cont.norm)).add (continuous_const.mul P.cont.norm))
  obtain ⟨C,hC⟩ := hQ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro F A m hl ho t ht T act w hw
  have hp := zero_lt_one.trans_le ht
  have hs := hl.dist_le_mul w 1
  rw [ho,dist_zero_right] at hs
  apply (m.estimate hk h ht gen T act w).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have b := (le_abs_self (c w)).trans ((hC w hw).trans (le_max_left C 0))
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs le_rfl) le_rfl)
    (norm_nonneg _)) b

end QINilpotent.PaperI.Geometry
