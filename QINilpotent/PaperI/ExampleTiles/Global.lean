module

public import QINilpotent.PaperI.ExampleTiles.Tiling

/-! Every tiling is a smooth contact diffeomorphism. Its two global metric constants are bounded by the supremum of the constants of its cells. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis Paths Metric
namespace Tiling
variable {D : Recipe} (P : Tiling D)

theorem smooth : Smooth P.map := by
  rw [Smooth,contDiff_iff_contDiffAt]
  intro v
  refine (ContDiff.contDiffAt (x := v) (P.tile (H.coord.symm v)).smooth).congr_of_eventuallyEq ?_
  exact (H.chart.symm.continuous.continuousAt.eventually (P.near _)).mono fun _ he => congrArg H.coord he.1

theorem inverse_smooth : Smooth P.map.symm := by
  rw [Smooth,contDiff_iff_contDiffAt]
  intro v
  refine (ContDiff.contDiffAt (x := v) (P.tile (H.coord.symm v)).inverse_smooth).congr_of_eventuallyEq ?_
  exact (H.chart.symm.continuous.continuousAt.eventually (P.near _)).mono fun _ he => congrArg H.coord he.2.1

theorem speed {γ : ℝ → H} {s : ℝ} {v : V} (h : Speed e γ s v) :
    Speed e (P.map ∘ γ) s (P.frame (γ s) v) := by
  obtain ⟨hx,hy,hz⟩ := speed_iff.mp h
  have hc : ContinuousAt γ s :=
    H.chart.symm.continuous.continuousAt.comp ((hx.continuousAt.prodMk hy.continuousAt).prodMk hz.continuousAt)
  have he : P.map ∘ γ =ᶠ[𝓝 s] (P.tile (γ s)).map ∘ γ :=
    (hc.eventually (P.near _)).mono fun _ u => u.1
  refine ((P.tile (γ s)).speed h).congr_of_eventuallyEq ?_
  filter_upwards [he] with t ht
  rw [he.eq_of_nhds,ht]

theorem bilip {K : ℝ} (hk : 1 ≤ K) (bound : ∀ g, D.factor (P.tile g).t ≤ K) : Bi e P.map K := by
  refine Heis.bi P.smooth P.inverse_smooth hk fun a t v h => ⟨_,P.speed h,?_⟩
  have hb := (P.tile (a t)).bounds (a t) v
  exact ⟨hb.1.trans (mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _)),
    hb.2.trans (mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _))⟩

theorem uniform : Bi e P.map (D.factor D.time) := by
  apply P.bilip (D.factor_one _)
  intro g
  have hp := D.B_pos
  unfold Recipe.factor
  rw [abs_of_pos D.time_pos]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.tile g).small (by positivity))

end Tiling

end QINilpotent.PaperI.Examples.Contact
