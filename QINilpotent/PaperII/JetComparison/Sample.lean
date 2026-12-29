module

public import QINilpotent.PaperII.JetComparison.WindowBound

/-! Change of variables in a local sample at fixed width. The
positive Haar factor may depend on the width. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] (D : Dilations G)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {f : G → ℝ} {r s t R u : ℝ}

noncomputable def scaleFactor {r : ℝ} (hr : 0 < r) : ℝ := by
  have : IsHaarMeasure (μ.map (D.δ r)) := (D.δ r).isHaarMeasure_map μ
    (D.continuous hr) (D.symm_continuous hr)
  exact ((μ.map (D.δ r)).haarScalarFactor μ : ℝ)

variable [IsIsometricSMul G G]

theorem sample_eq (hr : 0 < r) (f : G → ℝ) (s : ℝ) (g : G) :
    sample D μ f r s g = scaleFactor D μ hr * ∫ x in ball g (r*s), f x ∂μ := by
  let d : G ≃ₜ G := ⟨(D.δ r).toEquiv,D.continuous hr,D.symm_continuous hr⟩
  have emb : MeasurableEmbedding (D.δ r) := d.measurableEmbedding
  have h : (D.δ r) ⁻¹' ball (1 : G) (r*s) = ball 1 s := by
    ext x
    rw [mem_preimage,mem_ball,mem_ball,show dist (D.δ r x) 1 = r * dist x 1 from
      by simpa only [map_one] using D.scale hr x 1,mul_lt_mul_iff_right₀ hr]
  have z : (fun x => g * x) ⁻¹' ball g (r*s) = ball 1 (r*s) := by
    ext x
    rw [mem_preimage,mem_ball,mem_ball]
    simp only [show dist (g*x) g = dist x 1 from by simpa using dist_mul_left g x 1]
  have : IsHaarMeasure (μ.map (D.δ r)) := (D.δ r).isHaarMeasure_map μ
    (D.continuous hr) (D.symm_continuous hr)
  have change := emb.setIntegral_map (μ := μ) (fun x => f (g*x)) (ball (1 : G) (r*s))
  rw [h,isMulLeftInvariant_eq_smul_of_regular (μ.map (D.δ r)) μ,
    Measure.restrict_smul,integral_smul_nnreal_measure] at change
  rw [← (measurePreserving_mul_left μ g).setIntegral_preimage_emb
    (MeasurableEquiv.mulLeft g).measurableEmbedding,z]
  exact change.symm

theorem scaleFactor_pos (hr : 0 < r) : 0 < scaleFactor D μ hr := by
  have eq := sample_eq D μ hr (fun _ => 1) 1 1
  simp only [sample,setIntegral_const,smul_eq_mul,mul_one] at eq
  have h := volume_pos D μ zero_lt_one
  rw [eq] at h
  exact pos_of_mul_pos_left h measureReal_nonneg

theorem sample_le (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hr : 0 < r) (hs : 0 ≤ s) (hr' : r ≤ 1) {g : G} (hg : g ∈ ball (1 : G) t) :
    sample D μ f r s g ≤ scaleFactor D μ hr * mass μ f (t+s) := by
  rw [sample_eq D μ hr]
  refine mul_le_mul_of_nonneg_left (integral_mono_measure (restrict_mono ?_ le_rfl)
    (Eventually.of_forall hn) ((hf.continuousOn.integrableOn_compact
      (compact_ball_one D (t+s))).mono_set ball_subset_closedBall)) (scaleFactor_pos D μ hr).le
  intro x hx
  rw [mem_ball,add_comm]
  exact (dist_triangle x g 1).trans_lt
    (add_lt_add ((mem_ball.mp hx).trans_le (mul_le_of_le_one_left hs hr')) (mem_ball.mp hg))

end QINilpotent.PaperII.Energy
