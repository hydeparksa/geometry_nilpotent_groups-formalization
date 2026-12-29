module

public import QINilpotent.PaperI.HorizontalMetric.Generate

/-! Taking infima over horizontal polygons gives a symmetric subadditive homogeneous length. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    {x y : G} {r s : ℝ}
variable {c : ℕ} [FiniteDimensional ℝ L] [IsTopologicalGroup G]
namespace Presentation
variable (P : Presentation e i c)

noncomputable def length (_P : Presentation e i c) (x : G) : ℝ :=
  sInf {r | Polygon e i x r}

omit [FiniteDimensional ℝ L] in
theorem length_le (h : Polygon e i x r) : P.length x ≤ r :=
  csInf_le ⟨0,fun _ hh => Polygon.nonneg hh⟩ h

theorem le_length : r ≤ P.length x ↔ ∀ s, Polygon e i x s → r ≤ s :=
  ⟨fun h _ hs => h.trans (P.length_le hs),fun h => le_csInf (P.reach x) h⟩

theorem nonneg (x : G) : 0 ≤ P.length x :=
  P.le_length.mpr fun _ w => w.nonneg

theorem length_one : P.length 1 = 0 := le_antisymm (P.length_le .start) (P.nonneg _)

theorem length_inv (x : G) : P.length x⁻¹ = P.length x := by
  refine le_antisymm (P.le_length.mpr fun _ w => P.length_le w.reverse) ?_
  refine P.le_length.mpr fun _ w => P.length_le ?_
  simpa using w.reverse

theorem length_mul (x y : G) : P.length (x*y) ≤ P.length x + P.length y := by
  rw [← sub_le_iff_le_add,P.le_length]
  intro s h
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',P.le_length]
  intro t k
  exact sub_le_iff_le_add'.mpr (P.length_le (h.join k))

theorem length_scale (hr : 0 < r) (x : G) : P.length (P.δ r x) = r * P.length x := by
  apply le_antisymm
  · rw [← div_le_iff₀' hr,P.le_length]
    exact fun _ w => (div_le_iff₀' hr).mpr (P.length_le (w.scale _ hr (P.scale hr)))
  · apply P.le_length.mpr
    intro s w
    have hh := P.length_le (w.scale (P.δ r).symm (inv_pos.mpr hr) (P.unscale hr))
    rwa [MulEquiv.symm_apply_apply,inv_mul_eq_div,le_div_iff₀' hr] at hh

end Presentation

end QINilpotent.PaperI.Geometry
