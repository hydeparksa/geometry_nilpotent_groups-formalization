module

public import QINilpotent.PaperI.HorizontalMetric.Compact

/-! Baire's theorem and dilation give arbitrarily short paths to every sufficiently near point. -/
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
variable [FiniteDimensional ℝ V]
open Metric

theorem bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g in 𝓝 (1 : G), P.length g < B := by
  have : T2Space G := e.exp.symm.isEmbedding.t2Space
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨n,y,hy⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => (P.compact n).isClosed) P.cover
  have ht : Tendsto (fun g : G => y*g) (𝓝 1) (𝓝 y) := by
    have h := (continuous_const.mul continuous_id : Continuous fun g : G => y*g).tendsto 1
    simp only [Pi.mul_apply,mul_one] at h
    exact h
  refine ⟨(n:ℝ)+n+1,by positivity,?_⟩
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hy)] with g hg
  have hh := P.length_mul y⁻¹ (y*g)
  rw [P.length_inv,inv_mul_cancel_left] at hh
  exact (hh.trans (add_le_add (P.bound n (interior_subset hy)) (P.bound n hg))).trans_lt
    (lt_add_one _)

theorem small (hr : 0 < r) : ∀ᶠ g in 𝓝 (1 : G), P.length g < r := by
  obtain ⟨B,hB,h⟩ := P.bounded
  have hp := div_pos hr hB
  have ht : Tendsto (P.δ (r/B)).symm (𝓝 1) (𝓝 1) := by
    simpa using (P.continuous hp).tendsto 1
  filter_upwards [ht.eventually h] with g hg
  have hh := mul_lt_mul_of_pos_left hg hp
  rwa [← P.length_scale hp,MulEquiv.apply_symm_apply,div_mul_cancel₀ _ hB.ne'] at hh

end Presentation

end QINilpotent.PaperI.Geometry
