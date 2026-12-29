module

public import QINilpotent.PaperII.Energy.Hole
public import QINilpotent.PaperII.Energy.Averaging

/-! The absorption step of red:caccioppoli. A small coefficient in
the estimate on enlarged balls gives a factor one eighth in the
estimate between two arbitrary intermediate radii. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] (D : Dilations G)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {f : G → ℝ} {r s t R u : ℝ}

noncomputable def mass (μ : Measure G) (f : G → ℝ) (s : ℝ) :=
  ∫ x in ball (1 : G) s, f x ∂μ

omit [SecondCountableTopology G] [IsTopologicalGroup G] in
include D in
theorem mass_mono (hf : LocalField μ f) (hn : ∀ x, 0 ≤ f x) : Monotone (mass μ f) := by
  intro s t h
  exact integral_mono_measure (restrict_mono (ball_subset_ball h) le_rfl) (Eventually.of_forall hn)
    ((hf.integrable.integrableOn_isCompact (compact_ball_one D t)).mono_set ball_subset_closedBall)

variable [IsIsometricSMul G G] [IsMulRightInvariant μ] {g : G → ℝ}

theorem averaged (hf : LocalField μ f) (hfn : ∀ x, 0 ≤ f x)
    (hg : LocalField μ g) (hgn : ∀ x, 0 ≤ g x)
    {ε C : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ C) (hr : 0 < r)
    (hs : s + r * (1/2) ≤ u) (ht : u + r * R ≤ t) (ht' : t ≤ 2)
    (h : ∀ y, sample D μ f r (1/2) y ≤
      ε * sample D μ f r R y + C * sample D μ g r R y) :
    μ.real (ball (1 : G) (1/2)) * mass μ f s ≤
      ε * (μ.real (ball (1 : G) R) * mass μ f t) +
      C * (μ.real (ball (1 : G) R) * mass μ g 2) := by
  have a := (sample_integrable D μ hf hr u R).const_mul ε
  have b := (sample_integrable D μ hg hr u R).const_mul C
  have step := integral_mono (sample_integrable D μ hf hr u (1/2)) (a.add b) h
  simp only [Pi.add_apply] at step
  rw [integral_add a b,integral_const_mul,integral_const_mul] at step
  exact (sample_lower D μ hf hfn hr hs).trans (step.trans
    (add_le_add (mul_le_mul_of_nonneg_left (sample_upper D μ hf hfn hr ht) he)
      (mul_le_mul_of_nonneg_left (sample_upper D μ hg hgn hr (ht.trans ht')) hc)))

theorem absorb (hR : 1 ≤ R) {C : ℝ} (hC : 0 ≤ C)
    (hf : LocalField μ f) (hfn : ∀ x, 0 ≤ f x) (hg : LocalField μ g) (hgn : ∀ x, 0 ≤ g x)
    (h : ∀ r : ℝ, 0 < r → ∀ y, sample D μ f r (1/2) y ≤
      μ.real (ball (1 : G) (1/2)) / (8 * μ.real (ball (1 : G) R)) * sample D μ f r R y +
      C * (r⁻¹)^2 * sample D μ g r R y) :
    mass μ f 1 ≤ (8 * (C * (2*R)^2 * μ.real (ball (1 : G) R) /
        μ.real (ball (1 : G) (1/2)))) * mass μ g 2 := by
  have pos := zero_lt_one.trans_le hR
  have hp := volume_pos D μ (by norm_num : (0 : ℝ) < 1/2)
  have hq := volume_pos D μ pos
  rw [mul_assoc]
  refine hole_filling (fun _ => MeasureTheory.integral_nonneg hfn)
    (fun _ h => mass_mono D μ hf hfn h) ?_
  intro s t _ hst ht
  let r := (t-s)/(2*R)
  have hr : 0 < r := div_pos (sub_pos.mpr hst) (by positivity)
  have eq : r * R = (t-s)/2 := by unfold r; field_simp
  have a : s + r * (1/2) ≤ (s+t)/2 := by nlinarith
  have b : (s+t)/2 + r * R ≤ t := by linarith
  rw [← mul_le_mul_iff_right₀ hp]
  refine (averaged D μ hf hfn hg hgn (by positivity) (by positivity)
    hr a b ht (h r hr)).trans_eq ?_
  have hne := sub_pos.mpr hst
  unfold r
  field_simp

end QINilpotent.PaperII.Energy
