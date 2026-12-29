module

public import QINilpotent.PaperII.Decay.Averaging

/-! The oscillation estimate at a fixed small radius. Choose the
smoothing width after the radius, and the energy threshold last. -/
@[expose] public section
namespace QINilpotent.PaperII.Decay
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Cartan Variation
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
    {r s : ℝ}

open Energy

theorem width {θ v : ℝ} (hθ : 0 < θ) (hv : 0 < v) :
    ∃ r : ℝ, 0 < r ∧ r ≤ θ ∧ r^2 ≤ v * θ^2 := by
  refine ⟨min θ (Real.sqrt v * θ),by positivity,min_le_left _ _,?_⟩
  refine (pow_le_pow_left₀ (by positivity) (min_le_right θ _) 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hv.le]

theorem oscillation_decay (hs : H.tensor.first = ⊥) (K : ℝ≥0) :
    ∃ U C : ℝ, 2 ≤ U ∧ 0 ≤ C ∧ ∀ θ : ℝ, 0 < θ → 3*θ ≤ 2 →
      ∃ δ > 0, ∀ B : G ≃ G, LipschitzWith K B → energy H μ B U < δ →
        ∃ b : V, oscillation H μ B b (2*θ) ≤
          C * μ.real (ball (1 : G) (2*θ)) * θ^2 * energy H μ B U := by
  obtain ⟨R,S,A,hR,hS,ha,k⟩ := centre_energy H μ K 2
  obtain ⟨T,P,ht,hp,d⟩ := translation_bound H μ K
  let U := max R (2 + T)
  have htU : 2 + T ≤ U := le_max_right _ _
  have hu : 2 ≤ U := by linarith
  obtain ⟨Q,hq,q⟩ := smooth_bound H μ hs S ha hu
  refine ⟨U,2 * (P + Q^2),hu,by positivity,fun θ hθ htθ => ?_⟩
  let v := μ.real (ball (1 : G) (2*θ))
  have hv : 0 < v := volume_pos D μ (by positivity)
  obtain ⟨r,hr,l,a⟩ := width hθ hv
  obtain ⟨φ,hφ⟩ := Mollifier.small e μ (ball_mem_nhds 1 hr)
  obtain ⟨δ,hδ,small⟩ := q θ hθ htθ φ (hφ.trans (ball_subset_ball l))
  refine ⟨δ,hδ,fun B hf eB => ?_⟩
  obtain ⟨z,hz⟩ := k U (le_max_left _ _) B hf
  let F := moved B z 1
  have lip : LipschitzWith K F := moved_lip hf z 1
  have eq : energy H μ F U = energy H μ B U := by simp only [F,energy,moved_gradient,one_mul]
  have ce : Centred μ e F 2 S (A * energy H μ F U) := eq.symm ▸ hz
  have step := small ⟨F,lip.locallyLipschitz,ce⟩ (eq.trans_lt eB)
  have rad : 2*θ + r*T ≤ U := by nlinarith
  have est := weighted_error H μ φ hφ lip.locallyLipschitz (d F lip r hr _ _ rad) step
  let b := smoothed H φ F 1
  refine ⟨b - H.horizontal.p 1 - H.horizontal.p z,?_⟩
  have osc : oscillation H μ B (b - H.horizontal.p 1 - H.horizontal.p z) (2*θ) =
      oscillation H μ F b (2*θ) := by
    apply setIntegral_congr_fun measurableSet_ball
    intro g _
    simp only [F,moved_offset,one_mul]
    congr 2
    abel
  rw [osc]
  refine est.trans ?_
  change 2 * (P * r^2 * energy H μ F U + v * (Q * θ * Real.sqrt (energy H μ F U))^2) ≤ _
  rw [eq,mul_pow,Real.sq_sqrt (energy_nonneg H μ B U)]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a hp)
      (energy_nonneg H μ B U)) le_rfl) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  dsimp only [v]
  ring

end QINilpotent.PaperII.Decay
