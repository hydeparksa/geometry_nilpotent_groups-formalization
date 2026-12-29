module

public import QINilpotent.PaperII.AuditIntro.Norm
public import QINilpotent.PaperII.RowLeaves.Close

/-! Parallel horizontal lines are sublinearly separated in both time directions. The assertion survives the intrinsic metric and Lipschitz horizontal projections. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module Set Filter Topology Metric NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
variable [FiniteDimensional ℝ L]
include H

theorem parallel (g h : G) (v : V) :
    Tendsto (fun t : ℝ => dist (g * e.exp (i (t • v))) (h * e.exp (i (t • v))) / |t|)
      (cocompact ℝ) (𝓝 0) := by
  let : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have large : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop :=
    tendsto_norm_cocompact_atTop
  let a (v : V) (t : ℝ) := dist (g * e.exp (i (|t| • v))) (h * e.exp (i (|t| • v))) / |t|
  have z (v : V) : Tendsto (a v) (cocompact ℝ) (𝓝 0) := by
    have b : ∀ᶠ r in 𝓝[>] (0:ℝ), D.δ r (e.exp (i (r⁻¹ • v))) ∈
        closedBall 1 (dist (e.exp (i v)) 1) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [H.scale hr,smul_inv_smul₀ (ne_of_gt hr)]
      exact mem_closedBall.mpr le_rfl
    have p := (RowLeaves.close D (z := fun r => e.exp (i (r⁻¹ • v))) b g h).comp
      (tendsto_inv_atTop_nhdsGT_zero.comp large)
    simpa only [a,Function.comp_def,inv_inv,div_eq_inv_mul] using p
  have p := (z v).add (z (-v))
  rw [add_zero] at p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds p
    (.of_forall fun _ => div_nonneg dist_nonneg (abs_nonneg _)) ?_
  filter_upwards with t
  rcases le_total 0 t with l|l
  · exact le_add_of_le_of_nonneg (by simp [a,abs_of_nonneg l]) (div_nonneg dist_nonneg (abs_nonneg _))
  · exact le_add_of_nonneg_of_le (div_nonneg dist_nonneg (abs_nonneg _)) (by simp [a,abs_of_nonpos l])

variable [FiniteDimensional ℝ V] [IsIsometricSMul G G]

theorem parallel_intrinsic (g h : G) (v : V) :
    Tendsto (fun t : ℝ => horizontalDist e i (g * e.exp (i (t • v))) (h * e.exp (i (t • v))) / |t|)
      (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C,c,d⟩ := comparison H
  have p := (parallel H g h v).const_mul C
  rw [mul_zero] at p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds p ?_ ?_
  · filter_upwards with t
    refine div_nonneg ?_ (abs_nonneg _)
    exact nonneg_of_mul_nonneg_right (dist_nonneg.trans (d _ _).1) c
  filter_upwards with t
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (d _ _).2 (abs_nonneg _)

theorem parallel_images {F : G → G} (l : intrinsicLip e i F) (g h : G) (v : V) :
    Tendsto (fun t : ℝ => t⁻¹ • (H.horizontal.p (F (g * e.exp (i (t • v)))) -
      H.horizontal.p (F (h * e.exp (i (t • v)))))) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨k,u⟩ := (lip_iff H F).mp l
  let : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨m,w⟩ := H.horizontal.proj_lip
  have p := (parallel H g h v).const_mul ((m*k:ℝ≥0):ℝ)
  rw [mul_zero] at p
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds p
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards with t
  rw [dist_zero_right,norm_smul,norm_inv,Real.norm_eq_abs,← dist_eq_norm,
    ← mul_div_assoc,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right ((w.comp u).dist_le_mul _ _) (abs_nonneg _)

end QINilpotent.PaperII.Audit
