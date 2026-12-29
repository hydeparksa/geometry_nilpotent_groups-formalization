module

public import QINilpotent.PaperI.VariationSegment.Half

/-! The divided second reading on a short segment has a uniform superlinear bound. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {R : Triple V Z} (T : Truncation P R)
variable [LocallyCompactSpace G] [IsIsometricSMul G G] {K : ℝ} {S : Set ℝ}

theorem segment₂ (hk : 0 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S : Set ℝ} {a : V} {γ : ℝ → G} {u : ℝ → V} {ε : ℝ},
      Convex ℝ S → Trace P a γ u ε → Control S K ε a u →
      Controlled S (fun s t => second T ε (segment P a γ s t)) B := by
  obtain ⟨C,hC,est⟩ := bound₂ R hk
  refine ⟨sewing C,sewing_pos hC,?_⟩
  intro S a γ u ε cv h ctrl
  obtain ⟨L,hL⟩ := h.distance
  obtain ⟨B,hB⟩ := crude (S := S) D T.cw (unit_w T) T.scale₂ le_rfl hL ε
  intro s' t' st'
  refine Controlled.uniform (g := fun s t => second T ε (segment P a γ s t)) (K := B)
    (fun {_ _} st => hB st) cv ?_ st'
  intro s t st
  obtain ⟨hv,hp,hq⟩ := ctrl.halves cv st
  dsimp only
  rw [segment_mul _ _ _ s (midpoint ℝ s t) t,update₂ T ctrl.pos (h.first_seg _ _)
    (h.first_seg _ _),add_sub_cancel_left]
  exact est ⟨ctrl.pos.le,ctrl.small⟩ (scale_nonneg s t) hv hp hq

end QINilpotent.PaperI.Geometry.Variation
