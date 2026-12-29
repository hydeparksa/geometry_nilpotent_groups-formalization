module

public import QINilpotent.PaperII.LocalDegree.Scaling

/-! At a regular centre, one fixed cut-off suffices for the
tangent map and every rescaling restricted to the given window.
The support of this cut-off eventually lies inside the window. -/
@[expose] public section
namespace QINilpotent.PaperII.LocalDegree
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Degree Crossing

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {A : G →* G} {χ η : Kernel e}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem contract (D : Dilations G) (a : U ∈ 𝓝 x) (k : IsCompact K) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (fun y => x * D.δ r y) '' K ⊆ U := by
  obtain ⟨ε,p,s⟩ := Metric.mem_nhds_iff.mp a
  obtain ⟨R,b⟩ := k.isBounded.subset_closedBall 1
  have t : Tendsto (fun r : ℝ => r*R) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).mul_const R
  filter_upwards [t.eventually (gt_mem_nhds p),self_mem_nhdsWithin] with r h q
  rintro _ ⟨y,m,rfl⟩
  apply s
  rw [Metric.mem_ball,dist_zoom D x y q]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mem_closedBall.mp (b m))
    (le_of_lt (show 0 < r from q))) h

omit [IsTopologicalGroup G] in
theorem plateau (m : limitAt D F x A) (b : Continuous A) (j : signed e D F x ≠ 0)
    (k : Fits F U W x) (η : Kernel e) :
    ∃ χ : Kernel e, covers A χ η ∧ ∀ r > 0, ∀ y, x * D.δ r y ∈ U →
      PaperII.rescale D F x r y ∈ tsupport η.val → χ.val y = 1 := by
  obtain ⟨B,hB,u⟩ := undo m b j
  obtain ⟨M,h⟩ := k.controls
  obtain ⟨R,s⟩ := (test_compact η).isCompact.isBounded.subset_closedBall 1
  obtain ⟨χ,a⟩ := Forms.plateau e (((test_compact η).isCompact.image hB).union
    (compact_ball_one D (|M| * R)))
  refine ⟨χ,fun y z => a y (Or.inl ⟨A y,z,u y⟩),fun r p y f t => ?_⟩
  apply (a y (Or.inr ?_)).eq_of_nhds
  rw [mem_closedBall,← mul_le_mul_iff_right₀ p,← dist_zoom D x y p]
  have z := mul_le_mul_of_nonneg_left (mem_closedBall.mp (s t)) p.le
  rw [← dist_zoom D (F x) _ p,PaperII.rescale,MulEquiv.apply_symm_apply,mul_inv_cancel_left] at z
  exact (h _ f).trans ((mul_le_mul_of_nonneg_right (le_abs_self M) dist_nonneg).trans
    ((mul_le_mul_of_nonneg_left z (abs_nonneg M)).trans_eq (mul_left_comm _ _ _)))

end QINilpotent.PaperII.LocalDegree
