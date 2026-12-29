module

public import QINilpotent.PaperII.Leaf.First
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Local estimates for scalar multipliers. On any fixed compact
set a globally Lipschitz extension agrees in a neighbourhood. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem extend_near (ha : LocallyLipschitz a) (hs : IsCompact s) :
    ∃ (b : E → ℝ) (k : ℝ≥0), LipschitzWith k b ∧ ∀ x ∈ s, a =ᶠ[𝓝 x] b := by
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall 0
  obtain ⟨k,l⟩ := ha.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:E) (R+1))
  obtain ⟨b,hb,h⟩ := l.extend_real
  refine ⟨b,k,hb,fun x hx => ?_⟩
  have t : x ∈ ball (0:E) (R+1) :=
    mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp (hR hx)) (lt_add_one _))
  exact eventually_of_mem (isOpen_ball.mem_nhds t) fun _ hy => h (ball_subset_closedBall hy)

theorem ae_diff (ha : LocallyLipschitz a) : ∀ᵐ x ∂μ, DifferentiableAt ℝ a x := by
  have h (n : ℕ) : ∀ᵐ x ∂μ, x ∈ closedBall (0:E) n → DifferentiableAt ℝ a x := by
    obtain ⟨b,k,l,t⟩ := extend_near ha (isCompact_closedBall _ n)
    filter_upwards [l.ae_differentiableAt] with x hx using
      fun m => hx.congr_of_eventuallyEq (t x m)
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨n,hn⟩ := exists_nat_ge (dist x 0)
  exact hx n hn

omit [MeasurableSpace E] [BorelSpace E] in
theorem local_bound (ha : LocallyLipschitz a) (hs : IsCompact s) :
    ∃ K : ℝ≥0, ∀ x ∈ s, ‖fderiv ℝ a x‖ ≤ K := by
  obtain ⟨b,k,l,t⟩ := extend_near ha hs
  refine ⟨k,fun x hx => ?_⟩
  rw [(t x hx).fderiv_eq]
  exact norm_fderiv_le_of_lipschitz ℝ l

theorem compact_lip_at {A : Type*} [MetricSpace A] {a : A → ℝ} (u : A)
    (cp : ∀ r, IsCompact (closedBall u r)) (ha : LocallyLipschitz a) (hs : HasCompactSupport a) :
    ∃ K, LipschitzWith K a := by
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall u
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous ha.continuous
  obtain ⟨k,l⟩ := ha.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (cp (R+1))
  let C := max k (2 * B.toNNReal)
  refine ⟨C,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases h : 1 ≤ dist x y
  · have t : 2 * B ≤ C := (mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal B)
      (by norm_num : (0:ℝ) ≤ 2)).trans (by simp only [C,NNReal.coe_max,NNReal.coe_mul,NNReal.coe_ofNat]; exact le_max_right ..)
    exact (dist_le_norm_add_norm _ _).trans ((add_le_add (hB x) (hB y)).trans
      ((two_mul B).symm.le.trans (t.trans (le_mul_of_one_le_right C.coe_nonneg h))))
  have m : ∀ z ∈ tsupport a, ∀ w, dist z w < 1 → w ∈ closedBall u (R+1) := by
    intro z hz w hw
    have r := mem_closedBall.mp (hR hz)
    exact (dist_triangle_left w u z).trans (by linarith)
  have small : dist x y < 1 := lt_of_not_ge h
  have p := l.weaken (show k ≤ C from le_max_left ..)
  by_cases t : x ∈ tsupport a
  · exact p.dist_le_mul x (m x t _ (by simp)) y (m x t _ small)
  by_cases q : y ∈ tsupport a
  · exact p.dist_le_mul x (m y q _ (by rwa [dist_comm])) y (m y q _ (by simp))
  rw [image_eq_zero_of_notMem_tsupport t,image_eq_zero_of_notMem_tsupport q,dist_self]
  positivity

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact_lip (ha : LocallyLipschitz a) (hs : HasCompactSupport a) :
    ∃ K, LipschitzWith K a :=
  compact_lip_at 0 (isCompact_closedBall _) ha hs

end QINilpotent.PaperII.Leaf
