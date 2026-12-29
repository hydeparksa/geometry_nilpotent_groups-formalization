module

public import QINilpotent.PaperI.ListWeights.Tent

/-! Two compactness bounds. Products of bounded boxes are bounded, and on
them left translation costs the logarithmic size of its multiplier. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}
variable {D ρ R N : ℝ} {f k : C_c(G, ℝ)}

variable [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ L] in
theorem disc_large (e : ExpChart G L) {K : Set G} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ K ⊆ disc e B := by
  obtain ⟨B,h⟩ := hK.exists_bound_of_continuousOn e.exp.symm.continuous.continuousOn
  exact ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun _ hg => (h _ hg).trans (le_max_left _ _)⟩

theorem enlarge_disc [IsTopologicalGroup G] (e : ExpChart G L) (A R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ disc e R ⊆ disc e B ∧
      ∀ z ∈ disc e A, ∀ g, z*g ∈ disc e R → g ∈ disc e B := by
  obtain ⟨B,hb,h⟩ := disc_large e ((compact_disc e R).union
    ((compact_disc e A).mul (compact_disc e R)))
  refine ⟨B,hb,fun _ hg => h (Or.inl hg),fun z hz g hg => ?_⟩
  exact h (Or.inr ⟨z⁻¹,disc_inv hz,z*g,hg,inv_mul_cancel_left _ _⟩)

theorem product_lip (law : smoothLaw e) (A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ disc e A, ∀ g ∈ disc e B,
      ‖e.exp.symm (z*g) - e.exp.symm g‖ ≤ C * ‖e.exp.symm z‖ := by
  let R := max A B
  let K := Metric.closedBall (0 : L × L) R
  have sm : ContDiff ℝ ∞ e.product := law
  obtain ⟨C,c⟩ := (isCompact_closedBall (0 : L × L) R).exists_bound_of_continuousOn
    (sm.continuous_fderiv (by simp)).continuousOn
  have b (x : L × L) (hx : x ∈ K) : ‖fderiv ℝ e.product x‖ ≤ max C 0 :=
    (c x hx).trans (le_max_left _ _)
  refine ⟨max C 0,le_max_right _ _,fun z hz g hg => ?_⟩
  have h1 : (0,e.exp.symm g) ∈ K := by
    have h := (mem_disc.mp hg).trans (le_max_right A B)
    simp only [K,Metric.mem_closedBall,dist_zero_right,Prod.norm_mk,norm_zero]
    exact max_le ((norm_nonneg _).trans h) h
  have h2 : (e.exp.symm z,e.exp.symm g) ∈ K := by
    simp only [K,Metric.mem_closedBall,dist_zero_right,Prod.norm_mk]
    exact max_le_max (mem_disc.mp hz) (mem_disc.mp hg)
  have he := (convex_closedBall (0 : L × L) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => sm.differentiable (by simp) x) b h1 h2
  simpa only [ExpChart.product,e.exp.apply_symm_apply,e.zero,one_mul,Prod.mk_sub_mk,
    sub_zero,sub_self,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)] using he

end QINilpotent.PaperI.Transfer
