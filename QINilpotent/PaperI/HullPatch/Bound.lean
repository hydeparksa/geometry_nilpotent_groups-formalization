module

public import QINilpotent.PaperI.HullPatch.Atlas

/-! Compactness of the site parameters bounds the derivative in the chart. Thus the same local Lipschitz bound works at every basepoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}

namespace Atlas
variable (A : Atlas L M) (law : smoothLaw e) (out : smoothLaw d)
include law out

theorem slice_bound (i : Fin (A.count + 1)) :
    ∃ C : ℝ, ∀ p ∈ A.params i, ∀ t : L, ‖t‖ ≤ A.radius → ‖centred e d p t‖ ≤ C * ‖t‖ := by
  have sm := centred_smooth (n := i.val) law out
  have hc : IsCompact (A.params i) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨C,hC⟩ := (hc.prod (isCompact_closedBall (0:L) A.radius)).exists_bound_of_continuousOn
    (sm.continuous_fderiv (by simp)).continuousOn
  refine ⟨C,fun p hp t ht => ?_⟩
  let T := ({p} : Set _) ×ˢ closedBall (0:L) A.radius
  have sub : T ⊆ A.params i ×ˢ closedBall (0:L) A.radius :=
    Set.prod_mono (Set.singleton_subset_iff.mpr hp) Subset.rfl
  have h₀ : (p,(0:L)) ∈ T := ⟨rfl,mem_closedBall_self A.pos.le⟩
  have h₁ : (p,t) ∈ T := ⟨rfl,mem_closedBall.mpr (by rwa [dist_zero_right])⟩
  have he := ((convex_singleton p).prod (convex_closedBall (0:L) A.radius)
    : Convex ℝ T).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => sm.differentiable (by simp) z) (fun z hz => hC z (sub hz)) h₀ h₁
  simpa only [Function.uncurry_apply_pair,centred_zero,sub_zero,Prod.mk_sub_mk,sub_self,
    Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)] using he

theorem bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : A.Param, ∀ t : L,
      ‖t‖ ≤ A.radius → ‖value e d p t‖ ≤ C * ‖t‖ := by
  choose D hD using A.slice_bound law out
  obtain ⟨C,hC⟩ := (Set.finite_range D).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun p t ht => ?_⟩
  exact (hD p.1 p.2.val p.2.property t ht).trans (mul_le_mul_of_nonneg_right
    ((hC (mem_range_self p.1)).trans (le_max_left _ _)) (norm_nonneg _))

theorem uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : G → H, A.Fits e d f → ∀ x : G, ∀ t : L,
      ‖t‖ ≤ A.radius → ‖d.exp.symm ((f x)⁻¹ * f (x * e.exp t))‖ ≤ C * ‖t‖ := by
  obtain ⟨C,hC,hh⟩ := A.bound law out
  refine ⟨C,hC,fun f hf x t ht => ?_⟩
  obtain ⟨p,hp⟩ := hf x
  rw [hp t ht]
  exact hh p t ht

end Atlas

end QINilpotent.PaperI.Hull
