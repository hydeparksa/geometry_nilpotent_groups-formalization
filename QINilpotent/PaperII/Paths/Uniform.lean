module

public import QINilpotent.PaperII.Paths.Walk

/-! Uniform pointwise bounds on based maps, their blocks and the
nonlinear part of the exponential differential. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    {B : G ≃ G} {K J : ℝ≥0} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
include D in
theorem based_bound (e : ExpChart G L) (K : ℝ≥0) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : G → G, LipschitzWith K F → F 1 = 1 →
      ∀ y ∈ closedBall (1 : G) T, ‖Stratified.displacement e F y‖ ≤ B := by
  obtain ⟨B,hB⟩ := (compact_ball_one D (T + K*T)).exists_bound_of_continuousOn
    e.exp.symm.continuous.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun F hf h y hy =>
    (hB _ ?_).trans (le_max_left _ _)⟩
  have b := hf.dist_le_mul y 1
  rw [h] at b
  rw [mem_closedBall,← dist_mul_left y,mul_inv_cancel_left,mul_one]
  rw [add_comm]
  exact (dist_triangle _ 1 _).trans (add_le_add
    (b.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) K.coe_nonneg))
    (by rw [dist_comm]; exact hy))

theorem block_bound (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : G → G, LipschitzWith K F →
      ∀ x, ‖(H.pansuBlock F x).toContinuousLinearMap‖ ≤ C := by
  have hc : Continuous H.horizontal.lift := e.exp.continuous.comp i.continuous_of_finiteDimensional
  obtain ⟨a,ha⟩ := ((isCompact_closedBall (0 : V) 1).image hc).isBounded.subset_closedBall 1
  obtain ⟨C,hC⟩ := (compact_ball_one D (K*a)).exists_bound_of_continuousOn
    H.horizontal.cont.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun F hf x => ?_⟩
  by_cases hx : pansuAt D F x
  · obtain ⟨A,h,ca⟩ := hx
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _)
    intro v hv
    have eq : H.pansuBlock F x v = H.horizontal.p (A (H.horizontal.lift v)) := by
      change H.first (pansu e D F x (i v)) = H.first (e.exp.symm _)
      rw [h.pansu_eq ca,e.logHom_apply]
      rfl
    change ‖H.pansuBlock F x v‖ ≤ _
    rw [eq]
    refine (hC _ ?_).trans (le_max_left _ _)
    have hv' : H.horizontal.lift v ∈ closedBall (1 : G) a :=
      ha (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hv.le))
    have step := (h.tangent.lip hf).dist_le_mul (H.horizontal.lift v) 1
    rw [map_one] at step
    exact mem_closedBall.mpr (step.trans (mul_le_mul_of_nonneg_left
      (mem_closedBall.mp hv') K.coe_nonneg))
  · have eq : H.pansuBlock F x = 0 := by
      ext v
      change H.first (pansu e D F x (i v)) = 0
      rw [pansu_zero e hx]
      simp
    rw [eq,map_zero,norm_zero]
    exact le_max_right _ _

theorem gradient_bound (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : G → G, LipschitzWith K F → ∀ x, ‖gradient H F x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := block_bound H K
  exact ⟨C + ‖ContinuousLinearMap.id ℝ V‖,by positivity,fun F hf x =>
    (norm_sub_le _ _).trans (add_le_add_left (h _ hf x) _)⟩

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] [LocallyCompactSpace G] in
include H in
theorem psi_bound (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : L, ‖k‖ ≤ R →
      ‖e.psi k‖ ≤ C ∧ ‖e.psi k - ContinuousLinearMap.id ℝ L‖ ≤ C * ‖k‖ := by
  have sm := ExpChart.smooth_psi H.smooth
  have z : e.psi 0 = ContinuousLinearMap.id ℝ L := by
    have eq : (fun y => e.product (0,y)) = id := by
      funext y
      simp [ExpChart.product,e.zero]
    rw [ExpChart.psi,eq]
    exact fderiv_id
  have cp := isCompact_closedBall (0 : L) (max R 0)
  obtain ⟨B,hB⟩ := cp.exists_bound_of_continuousOn sm.continuous.continuousOn
  obtain ⟨C,hC⟩ := (sm.of_le (m := 1) (by simp)).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact cp
  refine ⟨max B (C : ℝ),C.coe_nonneg.trans (le_max_right _ _),fun k hk => ?_⟩
  have h := mem_closedBall_zero_iff.mpr (hk.trans (le_max_left R 0))
  have d := hC.dist_le_mul k h 0 (mem_closedBall_self (le_max_right _ _))
  rw [dist_zero_right,dist_eq_norm,z] at d
  exact ⟨(hB k h).trans (le_max_left _ _),
    d.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end QINilpotent.PaperII.Energy
