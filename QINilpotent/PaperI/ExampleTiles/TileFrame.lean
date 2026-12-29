module

public import QINilpotent.PaperI.ExampleTiles.Tile

/-! The scaled differential on one cell, and the margin at both edges. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis Paths Metric
namespace Tile
variable {D : Recipe} (a : Tile D)

noncomputable def response (g : H) := D.response a.t a.R⁻¹ (a.phase g)

noncomputable def frame (g : H) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ _ + a.t • a.response g

theorem frame_apply (g : H) (v : V) : a.frame g v = v + a.t • a.response g v := rfl

theorem speed {γ : ℝ → H} {s : ℝ} {v : V} (h : Speed e γ s v) :
    Speed e (a.map ∘ γ) s (a.frame (γ s) v) := by
  have hc : Speed e (a.chart ∘ γ) s (δ a.R⁻¹ v) :=
    scale_speed (translate_speed h a.edge⁻¹) _
  have hf := D.flow_speed a.valid a.x hc
  have ht := translate_speed (scale_speed hf a.R) a.edge
  rw [D.scale_frame a.valid _ _ a.pos] at ht
  exact ht

theorem unit : a.R⁻¹ ∈ Icc (0:ℝ) 1 :=
  ⟨inv_nonneg.mpr a.pos.le,inv_le_one_of_one_le₀ a.scale⟩

theorem bounds (g : H) (v : V) :
    ‖a.frame g v‖ ≤ D.factor a.t * ‖v‖ ∧ ‖v‖ ≤ D.factor a.t * ‖a.frame g v‖ :=
  D.response_bi a.small a.unit _ _

theorem bilip : Bi e a.map (D.factor a.t) :=
  Heis.bi a.smooth a.inverse_smooth (D.factor_one _) fun _ _ _ h =>
    ⟨_,a.speed h,a.bounds _ _⟩

theorem support {g : H} (h : a.height g ∉ middle) :
    a.map g = g ∧ a.map.symm g = g ∧ a.response g = 0 := by
  refine ⟨a.fix h,by apply a.map.injective; rw [Equiv.apply_symm_apply,a.fix h],?_⟩
  exact (D.response_packet _).flat _ a.valid _ h

theorem lip (g h : H) : |a.height g-a.height h| ≤ |g.y-h.y| := by
  rw [height_eq,height_eq,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos a.pos]
  exact div_le_self (abs_nonneg _) a.scale

theorem stays_half (g : H) : a.height (a.map g) ∈ Ico (0:ℝ) 1 ↔ a.height g ∈ Ico (0:ℝ) 1 := by
  by_cases h : a.height g ∈ middle
  · have u := Recipe.interior h
    have v := Recipe.interior ((a.stays g).mpr h)
    exact iff_of_true ⟨v.1.le,v.2⟩ ⟨u.1.le,u.2⟩
  rw [a.fix h]

end Tile

end QINilpotent.PaperI.Examples.Contact
