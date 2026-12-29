module

public import QINilpotent.PaperII.Paths.Control

/-! Endpoint comparisons used in red:jets and red:zero. All constants
are uniform in the scale, the initial point and the map. -/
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
    {T a : ℝ}

theorem compare_relative (K : ℝ≥0) (U : ℝ) :
    ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ (B : G ≃ G), LipschitzWith K B →
      ∀ r : ℝ, 0 < r → ∀ s R : ℝ, s + r*T ≤ R → ∀ y ∈ closedBall (1 : G) U,
      (∫ g in ball (1 : G) s, ‖relativeLog e D B r g y‖^2 ∂μ) ≤ C * energy H μ B R := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := Weak.haar_right e D μ H.smooth
  obtain ⟨n,a,T,ha,hT,inc,sub⟩ := words_ball H.generates U
  obtain ⟨C,hC,h⟩ := relative_control H μ K a T
  refine ⟨T,factor C n * C,hT,mul_nonneg (factor_nonneg _ _) hC,
    fun B hf r hr s R hs y hy => ?_⟩
  have f := (gradient_field H μ hf.locallyLipschitz).postcomp
    (P := fun v : V →L[ℝ] V => ‖v‖^2) (by fun_prop)
  exact (h B hf r hr).word f (fun _ => sq_nonneg _) hr hC hC hs ha.le sub (inc hy)

theorem compare_offset (K : ℝ≥0) (U : ℝ) :
    ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ (B : G ≃ G), LipschitzWith K B →
      ∀ s R : ℝ, s + T ≤ R → ∀ y ∈ closedBall (1 : G) U,
      (∫ g in ball (1 : G) s, ‖relativeLog e D B 1 g y‖^2 ∂μ) ≤
        C * oscillation H μ B 0 R := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := Weak.haar_right e D μ H.smooth
  obtain ⟨n,a,T,ha,hT,inc,sub⟩ := words_ball H.generates U
  obtain ⟨A,C,hA,hC,h⟩ := higher_control H μ K a T
  let J := 4 * ‖i.toContinuousLinearMap‖^2
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨T,2 * (factor A n * C) + J * 2,hT,by have := factor_nonneg A n; positivity,
    fun B hf s R hs y hy => ?_⟩
  let f (z : G) := ‖H.offset B z‖^2
  have cf : Continuous f := (H.offset_local hf.locallyLipschitz).continuous.norm.pow 2
  have df := field_continuous μ cf
  have sr : s + 1 * T ≤ R := by rwa [one_mul]
  have hw := (h B hf).word df (fun _ => sq_nonneg _) zero_lt_one hA hC sr ha.le sub (inc hy)
  have w := forcing_bound D μ df (fun _ => sq_nonneg _) hJ zero_lt_one (sub (inc hy)) sr
  rw [delta_one H] at w
  have cp := compact_ball_one D s
  have i₁ := ((h B hf).square y s).const_mul 2
  have i₂ : IntegrableOn (fun g => J * (f g + f (g*y))) (ball (1 : G) s) μ :=
    ((continuous_const.mul (cf.add (cf.comp
      (continuous_id.mul continuous_const)))).continuousOn.integrableOn_compact cp).mono_set
        ball_subset_closedBall
  have ck : Continuous (fun g => relativeLog e D B 1 g y) :=
    (relative_cont e D hf.continuous zero_lt_one).comp (continuous_id.prodMk continuous_const)
  have i₀ : IntegrableOn (fun g => ‖relativeLog e D B 1 g y‖^2) (ball (1 : G) s) μ :=
    ((ck.norm.pow 2).continuousOn.integrableOn_compact cp).mono_set ball_subset_closedBall
  have b := setIntegral_mono_on i₀ (i₁.fun_add i₂) measurableSet_ball
    (fun g _ => split_relative H B g y)
  rw [integral_add i₁ i₂,integral_const_mul] at b
  have eq : oscillation H μ B 0 R = mass μ f R := by simp [oscillation,mass,f]
  rw [eq,add_mul,mul_assoc (2 : ℝ),mul_assoc J]
  exact b.trans (add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num)) w)

end QINilpotent.PaperII.Energy
