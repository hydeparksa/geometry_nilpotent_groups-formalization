module

public import QINilpotent.PaperII.Energy.Integral
public import QINilpotent.PaperII.Energy.Iteration

/-! The global argument of red:energy from its two local estimates.
Both are stated on fixed balls by putting the rescaling into the map.
No normalisation of Haar measure is necessary. -/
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
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {r s : ℝ}

noncomputable def oscillation (F : G → G) (b : V) (r : ℝ) :=
  ∫ x in ball (1 : G) r, ‖H.offset F x - b‖^2 ∂μ

def Caccioppoli (M : Subgroup (V ≃ₗ[ℝ] V)) (K J : ℝ≥0) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ B : G ≃ G, Admissible μ H.horizontal M K J B →
    ∀ b : V, energy H μ B 1 ≤ C * oscillation H μ B b 2

def SmallEnergy (M : Subgroup (V ≃ₗ[ℝ] V)) (K J : ℝ≥0) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∃ δ : ℝ, 0 < δ ∧
    ∀ B : G ≃ G, Admissible μ H.horizontal M K J B → energy H μ B 1 < δ →
      energy H μ (zoom D B θ) 1 ≤ C * energy H μ B 1

omit [FiniteDimensional ℝ V] [SecondCountableTopology G]
    [IsIsometricSMul G G] in
theorem offset_integrable (hf : Continuous F) (b : V) (r : ℝ) :
    IntegrableOn (fun x => ‖H.offset F x - b‖^2) (ball (1 : G) r) μ := by
  have hc : Continuous (H.offset F) := (H.horizontal.cont.comp hf).sub H.horizontal.cont
  exact (((hc.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
    (compact_ball_one D r)).mono_set ball_subset_closedBall

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [IsIsometricSMul G G] in
theorem offset_bound (hf : LipschitzWith K B) {R : ℝ}
    (h : ∀ x, ‖H.offset B x‖ ≤ R) (hr : 0 < r) :
    r^2 * oscillation H μ (zoom D B r) 0 2 ≤ μ.real (ball (1 : G) 2) * R^2 := by
  have f : μ (closedBall (1 : G) 2) < ⊤ := (compact_ball_one D 2).measure_lt_top
  have u := offset_integrable H μ (zoom_lip D hf hr).continuous 0 2
  have b := setIntegral_mono_on u
    (integrableOn_const (C := (r⁻¹ * R)^2) (measure_mono ball_subset_closedBall |>.trans_lt f).ne)
    measurableSet_ball (fun x _ => by
      rw [sub_zero,zoom_offset H B hr,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹)]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (h _) (by positivity)) 2)
  rw [setIntegral_const,smul_eq_mul] at b
  refine (mul_le_mul_of_nonneg_left b (sq_nonneg r)).trans_eq ?_
  field_simp

theorem bounded_of_estimates (cacc : ∀ K J, Caccioppoli H μ M K J)
    (decay : ∀ K J, SmallEnergy H μ M K J) : constrainedRigidity μ H.horizontal M := by
  rintro B k l hf hi hd hm ⟨R,hR⟩
  have h : Admissible μ H.horizontal M k l B := ⟨hf,hi,hd,hm⟩
  obtain ⟨C,hC,hc⟩ := cacc k l
  obtain ⟨A,hA,hsmall⟩ := decay k l
  have lim : Tendsto (fun θ : ℝ => θ^2 * A) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul] using (hz.pow 2).mul_const A
  have tp : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ,⟨δ,hδ,step⟩,hp,ht,hs⟩ := (hsmall.and
    (tp.and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)).and (lim.eventually (gt_mem_nhds zero_lt_one))))).exists
  have t : 0 < θ := hp
  apply translation_of_zero_tail H μ hf
  refine vanish_on_tail (A := C * (μ.real (ball (1 : G) 2) * R^2))
    (fun _ => energy_nonneg H μ _ _) ?_ hA t (le_of_lt ht) hs hδ ?_
  · intro r hr
    refine (mul_le_mul_of_nonneg_left (hc _ (h.dilate hr) 0) (sq_nonneg r)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (offset_bound H μ hf hR hr) hC
  · intro r hr small
    rw [← zoom_zoom H B hr t]
    exact step _ (h.dilate hr) small

end QINilpotent.PaperII.Energy
