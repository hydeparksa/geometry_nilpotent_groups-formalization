module

public import QINilpotent.PaperII.Variation.Estimate

/-! Join the two variations after one target translation.
Neither the energy nor the test integral sees this translation.
The enlargement is fixed before the small constant is chosen. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Weak Cartan
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {Ω : Set G} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {F : G → G} {k : G → L}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]

open Energy

theorem test_bound (K : ℝ≥0) (ζ : Kernel e) (hζ : Cut e 1 2 ζ)
    {P : (L →L[ℝ] L) → ℝ} (hp : HomologyTest e D P) (hs : Stationary e i P)
    (h0 : P (ContinuousLinearMap.id ℝ L) = 0) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧
      ∀ B : G ≃ G, LipschitzWith K B →
        ‖testIntegral μ D ζ P B‖ ≤ ε * energy H μ B U + A * oscillation H μ B 0 U := by
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  obtain ⟨R,hr,hw⟩ := window_exists φ H
  obtain ⟨T,S,C,ht,hS,hc,k⟩ := red_zero H μ K (2+R)
  obtain ⟨V,hv,b⟩ := integrated_scale φ H hp hζ hw (by linarith) hS h0 K
  obtain ⟨X,hx,d⟩ := red_variation H μ ζ hζ.support hp hs (by linarith : 2 ≤ 2+R) S
  let U := max 2 (max T V)
  have h2 : 2 ≤ U := le_max_left _ _
  have tl : T ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have vl : V ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨U,ht.trans tl,fun ε he => ?_⟩
  have pos := half_pos he
  obtain ⟨A,ha,a⟩ := b _ pos
  let Y := X^2 / (4*(ε/2))
  have hy : 0 ≤ Y := by unfold Y; positivity
  refine ⟨(A+Y)*C,by positivity,fun B hf => ?_⟩
  obtain ⟨z,hz,hb⟩ := k U tl B hf
  let B' := moved B z 1
  have hf' : LipschitzWith K B' := moved_lip hf z 1
  have y := (d U h2 B' hf'.locallyLipschitz hz).trans (variation_young
    (log_nonneg e B' _) (energy_nonneg H μ B' U) pos)
  have w := a U vl B' hf' hz
  have et : testIntegral μ D ζ P B = testIntegral μ D ζ P B' := by
    simp only [B',testIntegral,moved_pansu,one_mul]
  have eg : energy H μ B U = energy H μ B' U := by
    simp only [B',energy,moved_gradient,one_mul]
  rw [et,eg]
  have triangle (x a : ℝ) : ‖x‖ ≤ ‖x+a‖ + ‖a‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (x+a) a
  refine ((triangle _ _).trans (add_le_add w y)).trans ?_
  calc
    _ = ε * energy H μ B' U + (A+Y) * logMass μ e B' (2+R) := by unfold Y; ring
    _ ≤ ε * energy H μ B' U + (A+Y) * (C * oscillation H μ B 0 U) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hb (add_nonneg ha hy)) _
    _ = _ := by ring

end QINilpotent.PaperII.Variation
