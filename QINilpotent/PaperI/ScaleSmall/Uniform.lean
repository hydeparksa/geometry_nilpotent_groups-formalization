module

public import QINilpotent.PaperI.InnerIncrement.Existence
public import QINilpotent.PaperI.CutPrimitive.Common

/-! Strong convergence of the cuts is uniform on every compact family of centred vectors. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {f : G → E} {B : Set G}

theorem uniform {P : ℕ → Space S} {K : Set E} (hK : IsCompact K)
    (ht : ∀ x ∈ K, Tendsto (fun j => (P j).P x) atTop (𝓝 x))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ j in atTop, ∀ x ∈ K, ‖(P j).perp.P x‖ ≤ ε := by
  obtain ⟨D,hd,hf,cov⟩ := hK.finite_cover_balls (half_pos he)
  have cut : ∀ᶠ j in atTop, ∀ y ∈ D, ‖(P j).perp.P y‖ < ε / 2 := by
    refine hf.eventually_all.mpr fun y hy => ?_
    have hh := Metric.tendsto_nhds.mp (ht y (hd hy)) _ (half_pos he)
    filter_upwards [hh] with j hj
    rw [Space.proj_perp,← dist_eq_norm,dist_comm]
    exact hj
  filter_upwards [cut] with j hj x hx
  obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp (cov hx)
  have hh : ‖(P j).perp.P (x-y)‖ < ε / 2 :=
    lt_of_le_of_lt ((P j).perp.W.norm_starProjection_apply_le _) (by
      rw [← dist_eq_norm]
      exact hyx)
  have h := (norm_add_le _ _).trans (add_le_add hh.le (hj y hy).le)
  rwa [← map_add,sub_add_cancel,add_halves] at h

end QINilpotent.PaperI.Scaling
