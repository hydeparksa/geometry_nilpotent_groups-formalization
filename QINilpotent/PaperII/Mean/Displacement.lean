module

public import QINilpotent.PaperII.Mean.Convergence

/-! The mean moves a locally Lipschitz map by at most a constant
times the scale on each compact set. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff
namespace Mollifier

universe u

variable {G V : Type*} {L : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G]

omit [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem centred_origin (hf : Continuous F) (hr : 0 < r) (x : G) :
    e.exp (φ.centred H (PaperII.rescale D F x r) 0) =
      (D.δ r).symm ((F x)⁻¹ * φ.mean H F r x) := by
  simp only [centred,e.exp.apply_symm_apply,Prod.fst_zero,Prod.snd_zero,Real.exp_zero,e.zero,
    mean_rescale φ H hf x 1 hr zero_lt_one,map_one,mul_one]

theorem displacement_bound (hf : LocallyLipschitz F) {S : Set G} (hs : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ 1 →
      dist (φ.mean H F r x) (F x) ≤ B * r := by
  obtain ⟨R,_,bd⟩ := φ.jet_bound H Profile.IsJet.base hf
    (isCompact_singleton (x := (0 : ℝ × L))) hs
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : L) R).exists_bound_of_continuousOn
    (e.exp.continuous.dist (continuous_const (y := 1))).continuousOn
  refine ⟨max C 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun x hx r hr le => ?_⟩
  let z := φ.centred H (PaperII.rescale D F x r) 0
  have b := hC z (mem_closedBall.mpr (by rw [dist_zero_right]; exact bd x hx r hr le _ rfl))
  rw [Real.norm_of_nonneg dist_nonneg] at b
  have eq : dist (φ.mean H F r x) (F x) = r * dist (e.exp z) 1 := by
    rw [← dist_zoom D (F x) (e.exp z) hr]
    unfold z
    rw [φ.centred_origin H hf.continuous hr,MulEquiv.apply_symm_apply,mul_inv_cancel_left]
  rw [eq,mul_comm (max C 1)]
  exact mul_le_mul_of_nonneg_left (b.trans (le_max_left _ _)) hr.le

theorem pointwise (hf : LocallyLipschitz F) (x : G) :
    Tendsto (fun r => φ.mean H F r x) (𝓝[>] 0) (𝓝 (F x)) := by
  obtain ⟨B,_,bd⟩ := φ.displacement_bound H hf (isCompact_singleton (x := x))
  rw [tendsto_iff_dist_tendsto_zero]
  have zero := (tendsto_id.mono_right nhdsWithin_le_nhds :
    Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul B
  rw [mul_zero] at zero
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ zero
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr using bd x rfl r hr.1 hr.2.le

end Mollifier
end QINilpotent.PaperII
