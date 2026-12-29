module

public import QINilpotent.PaperI.HorizontalMetric.Polygon

/-! Generation by horizontal curves before the choice of a homogeneous metric. -/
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

structure Presentation (e : ExpChart G L) (i : V →ₗ[ℝ] L) (c : ℕ) where
  central : CentralFiltration e c
  injective : Function.Injective i
  generate : ∀ N : Submodule ℝ L, (∀ v, i v ∈ N) →
    (∀ v y, y ∈ N → e.ad (i v) y ∈ N) → N = ⊤
  δ : ℝ → G ≃* G
  scale : ∀ ⦃r : ℝ⦄, 0 < r → ∀ v, δ r (e.exp (i v)) = e.exp (i (r • v))
  continuous : ∀ ⦃r : ℝ⦄, 0 < r → Continuous (δ r).symm

namespace Presentation
variable (P : Presentation e i c)
include P

theorem top {J : Subgroup G} (h : ∀ v, e.exp (i v) ∈ J) : J = ⊤ := by
  have hh (v : V) : i v ∈ e.directions J := by
    apply ExpChart.mem_directions
    intro t
    rw [← map_smul]
    exact h _
  exact ExpChart.top_of_directions P.central.smooth
    (P.generate _ hh (fun v _ hy => ExpChart.ad_directions P.central.smooth (hh v) hy))

theorem reach (x : G) : ∃ r, Polygon e i x r := by
  let J : Subgroup G := {
    carrier := {g | ∃ r, Polygon e i g r}
    one_mem' := ⟨_,.start⟩
    mul_mem' := by
      rintro _ _ ⟨_,h⟩ ⟨_,k⟩
      exact ⟨_,h.join k⟩
    inv_mem' := by rintro _ ⟨_,h⟩; exact ⟨_,h.reverse⟩ }
  have he : J = ⊤ := P.top fun v => ⟨_,.single e i v⟩
  change x ∈ J
  rw [he]
  exact Subgroup.mem_top _

omit [FiniteDimensional ℝ L] in
theorem unscale (hr : 0 < r) (v : V) : (P.δ r).symm (e.exp (i v)) = e.exp (i (r⁻¹ • v)) := by
  apply (P.δ r).injective
  rw [MulEquiv.apply_symm_apply,P.scale hr,smul_inv_smul₀ hr.ne']

end Presentation

end QINilpotent.PaperI.Geometry
