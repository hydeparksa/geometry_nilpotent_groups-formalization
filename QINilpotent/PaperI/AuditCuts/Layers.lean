module

public import QINilpotent.PaperI.OrdinaryLayers.Ordinary

/-! The bracket is uniquely determined by the two projections. The second projection may be an arbitrary linear map killing the third term. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M V W : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : M →ₗ[ℝ] V) (q : M →ₗ[ℝ] W)
    (onto : Function.Surjective p) (ker : p.ker = series D 1)

include onto ker in
theorem layer_bracket (kill : series D 2 ≤ q.ker) :
    ∃! γ : V →ₗ[ℝ] V →ₗ[ℝ] W, ∀ x y, q (d.ad x y) = γ (p x) (p y) := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let γ := (d.ad.toLinearMap₁₂.compl₁₂ s s).compr₂ q
  have t (x y : M) : q (d.ad x y) = q (d.ad x (s (p y))) := by
    have mem : y - s (p y) ∈ series D 1 := by
      rw [← ker,LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,hs,LinearMap.id_apply,sub_self]
    rw [← sub_eq_zero,← map_sub,← map_sub]
    exact kill ((intrinsic D).lower x mem)
  have br (x y : M) : q (d.ad x y) = γ (p x) (p y) := by
    change q (d.ad x y) = q (d.ad (s (p x)) (s (p y)))
    rw [t x y,ExpChart.ad_skew D.smooth x,map_neg,t _ x,
      ExpChart.ad_skew D.smooth (s (p y)),map_neg,neg_neg]
  refine ⟨γ,br,?_⟩
  intro γ' h
  ext u v
  obtain ⟨x,rfl⟩ := onto u
  obtain ⟨y,rfl⟩ := onto v
  exact (h x y).symm.trans (br x y)

noncomputable def ordinary_of_maps (γ : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (br : ∀ x y, q (d.ad x y) = γ (p x) (p y))
    (onto : Function.Surjective p) (ker : p.ker = series D 1) : Ordinary d V W where
  smooth := D.smooth
  p := p
  q := q
  γ := γ
  skew := by
    intro u v
    obtain ⟨x,rfl⟩ := onto u
    obtain ⟨y,rfl⟩ := onto v
    rw [← br,← br,ExpChart.ad_skew D.smooth x,map_neg]
  kill := by
    intro x y
    rw [← LinearMap.mem_ker,ker]
    exact (intrinsic D).lower x (p := 0) Submodule.mem_top
  br := br

end QINilpotent.PaperI.Scaling
