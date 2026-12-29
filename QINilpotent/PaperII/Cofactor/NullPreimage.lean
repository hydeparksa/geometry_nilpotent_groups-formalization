module

public import QINilpotent.PaperII.Cofactor.Centre

/-! No measurability of the set of regular points is required. Fix a
common lower bound and radius, then intersect with balls of smaller
diameter. The inverse on each image is Lipschitz. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff
open Stratified TopologicalSpace

variable {G : Type*} [Group G] [MetricSpace G] [SecondCountableTopology G]
    {F : G → G}

theorem lower_cover (F : G → G) :
    ∃ S : ℕ → ℕ → Set G, {x | lowerAt F x} ⊆ ⋃ n, ⋃ m, S n m ∧
      ∀ n m, ∀ x ∈ S n m, ∀ y ∈ S n m, dist x y ≤ ((n : ℝ) + 1) * dist (F x) (F y) := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  let S (n m : ℕ) := {x | x ∈ ball (denseSeq G m) (r n / 2) ∧
    ∀ y, dist y x < r n → r n * dist y x ≤ dist (F y) (F x)}
  refine ⟨S,?_,?_⟩
  · rintro x ⟨b,t,hb,ht,h⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hb ht)
    obtain ⟨m,hm⟩ := (denseRange_denseSeq G).exists_dist_lt x
      (show 0 < r n / 2 by unfold r; positivity)
    obtain ⟨l,u⟩ := lt_min_iff.mp hn
    exact mem_iUnion₂.mpr ⟨n,m,hm,fun y hy =>
      (mul_le_mul_of_nonneg_right l.le dist_nonneg).trans (h y (hy.trans u))⟩
  · rintro n m x ⟨hx,_⟩ y ⟨hy,h⟩
    have d : dist x y < r n := by
      linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y (denseSeq G m)]
    have b := h x d
    rwa [show r n = ((n : ℝ)+1)⁻¹ by simp [r],
      inv_mul_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)] at b

variable [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (D : Dilations G) (μ : Measure G) [IsHaarMeasure μ]
    {s : Set G}

include D in
theorem lower_piece_null {U : Set G} {K : ℝ≥0}
    (l : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ (K : ℝ) * dist (F x) (F y)) (hs : μ s = 0) :
    μ (U ∩ F ⁻¹' s) = 0 := by
  have inj : InjOn F U := by
    intro x hx y hy he
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    simpa only [he,dist_self,mul_zero] using l x hx y hy
  let T := U ∩ F ⁻¹' s
  have left := (inj.mono (show T ⊆ U from inter_subset_left)).leftInvOn_invFunOn
  have lip : LipschitzOnWith K (Function.invFunOn F T) (F '' T) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [left hx,left hy]
    exact l x hx.1 y hy.1
  have hn := lipschitzOn_null D μ lip (measure_mono_null (image_subset_iff.mpr inter_subset_right) hs)
  rwa [left.image_image] at hn

include D in
theorem lower_null (F : G → G) (hs : μ s = 0) :
    μ ({x | lowerAt F x} ∩ F ⁻¹' s) = 0 := by
  obtain ⟨S,cover,l⟩ := lower_cover F
  refine measure_mono_null (inter_subset_inter cover (Subset.refl _)) ?_
  simp_rw [iUnion_inter]
  exact measure_iUnion_null fun n => measure_iUnion_null fun m =>
    lower_piece_null D μ (K := ⟨(n : ℝ)+1,by positivity⟩) (l n m) hs

theorem regular_preimage {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (e : ExpChart G L) (hf : LocallyLipschitz F) (hs : μ s = 0) :
    μ ({x | pansuAt D F x ∧ signed e D F x ≠ 0} ∩ F ⁻¹' s) = 0 :=
  measure_mono_null (t := {x | lowerAt F x} ∩ F ⁻¹' s)
    (fun _ hx => ⟨red_center hf hx.1.1 hx.1.2,hx.2⟩) (lower_null D μ F hs)

end QINilpotent.PaperII
