module

public import QINilpotent.PaperI.BoxGap.Model

/-! On an ordinary limit the nonlinear term costs an inverse square root and the strictly upper part costs the gap power. -/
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

noncomputable def targetBlock (A : V ≃ₗ[ℝ] V) :=
  (clean f).comp (blocks f A.toLinearMap)

omit [Fintype ι] [FiniteDimensional ℝ V] in
theorem target_block (A : V ≃ₗ[ℝ] V) : IsBlock f (targetBlock f A) :=
  fun _ _ h => clean_block f _ _ (blocks_block f A.toLinearMap _ _ h)

variable {f P}

theorem Model.estimate (m : Model f P K F A) (hk : 0 ≤ K) (h : Gap f d) (ht : 1 ≤ t)
    (gen : generates P) (T : G →* G) (act : ∀ v, T (P.lift v) = P.lift (stretch f 1 t v))
    (w : G) :
    ‖normalBox f T t F w - targetBlock f A (P.p w)‖ ≤
      ‖(clean f).toContinuousLinearMap‖ *
        (‖F w‖ + K * ‖P.p w‖ + pieceBound f ^ 2 * K * ‖P.p w‖) * t^(-d) := by
  have hp := zero_lt_one.trans_le ht
  have h₁ := (clean f).toContinuousLinearMap.le_opNorm (F w - A (P.p w))
  have hd := (norm_sub_le (F w) _).trans (add_le_add le_rfl (m.bound (P.p w)))
  have ht' := Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg h.half)
  have he := h.linear ht m.iso.upper hk m.bound (P.p w)
  let y := conjugateBlock f t A.toLinearMap (P.p w)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (clean f y) _).trans ?_
  dsimp only [y,targetBlock,LinearMap.comp_apply]
  rw [m.displacement hp T act (gen.project act),norm_smul,Real.norm_of_nonneg (by positivity),
    ← map_sub]
  refine (add_le_add (mul_le_mul ht' (h₁.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
    (norm_nonneg _) (by positivity)) (((clean f).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _)))).trans_eq ?_
  ring

end QINilpotent.PaperI.Geometry
