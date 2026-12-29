module

public import QINilpotent.PaperI.VariationSegment.Second

/-! The same bisection estimate for the third reading now uses the uniform second bound on both halves. -/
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

theorem segment₃ [FiniteDimensional ℝ Z] (hk : 0 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S : Set ℝ} {a : V} {γ : ℝ → G} {u : ℝ → V} {ε : ℝ},
      Convex ℝ S → Trace P a γ u ε → Control S K ε a u →
      Controlled S (fun s t => third T ε (segment P a γ s t)) B := by
  obtain ⟨M,hM,two⟩ := segment₂ T hk
  obtain ⟨C,hC,est⟩ := bound₃ R hk hM.le
  refine ⟨sewing C,sewing_pos hC,?_⟩
  intro S a γ u ε cv h ctrl
  obtain ⟨L,hL⟩ := h.distance
  obtain ⟨B,hB⟩ := crude (S := S) D T.cz (unit_z T) T.scale₃ (by decide) hL ε
  have two' : Controlled S (fun s t => second T ε (segment P a γ s t)) M :=
    fun {_ _} st => two cv h ctrl st
  intro s' t' st'
  refine Controlled.uniform (g := fun s t => third T ε (segment P a γ s t)) (K := B)
    (fun {_ _} st => hB st) cv ?_ st'
  intro s t st
  obtain ⟨hv,hp,hq⟩ := ctrl.halves cv st
  obtain ⟨hw,hy⟩ := two'.halves hM.le cv st
  dsimp only
  rw [segment_mul _ _ _ s (midpoint ℝ s t) t,update₃ T ctrl.pos (h.first_seg _ _)
    (h.first_seg _ _),add_sub_cancel_left]
  exact (est ⟨ctrl.pos.le,ctrl.small⟩ (scale_nonneg s t) hv hp hq hw hy).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (scale_nonneg s t)
      (scale_le_one st.small) (by decide)) hC.le)

end QINilpotent.PaperI.Geometry.Variation
