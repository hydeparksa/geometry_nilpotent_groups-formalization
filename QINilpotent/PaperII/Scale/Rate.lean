module

public import QINilpotent.PaperII.Scale.Squares

/-! Estimate the logarithmic derivative. The first summand is
quadratic in the normalised jet error. The second pairs this error
with the actual logarithmic displacement. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Forms Weak
open Energy
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G] {K : ℝ≥0} {B : G ≃ G}
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {P : (L →L[ℝ] L) → ℝ} (hp : HomologyTest e D P)
    {ζ : Kernel e} (hz : Energy.Cut e 1 2 ζ)
    {R S : ℝ} (hw : Energy.Window φ D R) (hR : 0 ≤ R) (hS : 0 ≤ S)

noncomputable def rate (ζ : Kernel e) (P : (L →L[ℝ] L) → ℝ) (F : G → G) (r : ℝ) :=
  ∫ x, fluxError e P (Weak.gradient e ζ.val x)
    (Stratified.displacement e (φ.mean H F r) x) (jacobian e (φ.mean H F r) x)
    (φ.time H F r x) ∂μ

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V] in
include hp in
theorem rate_deriv (ζ : Kernel e) (hf : Continuous F) (s : ℝ) :
    HasDerivAt (fun t => remainder μ ζ P (φ.mean H F (Real.exp t)))
      (rate φ H ζ P F (Real.exp s)) s :=
  (mean_motion φ H hf).remainder_deriv H μ ζ hp s

omit [SecondCountableTopology G] [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
include hp hz in
theorem rate_bound (S M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : G → G, Continuous F →
      ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ x ∈ ball (1 : G) 2, ‖Stratified.displacement e (φ.mean H F r) x‖ ≤ S) →
      (∀ x, ‖φ.normalSpace H F r x‖ ≤ M) → ∀ A B : ℝ,
      logMass μ e (φ.mean H F r) 2 ≤ A →
      (∫ x in ball (1 : G) 2, (normalError φ H F r x)^2 ∂μ) ≤ B →
      ‖rate φ H ζ P F r‖ ≤ C*r*(B + Real.sqrt A * Real.sqrt B) := by
  obtain ⟨X,hx⟩ := (compact_ball_one D 2).exists_bound_of_continuousOn
    ((test_smooth ζ).gradient H.smooth).continuous.continuousOn
  obtain ⟨C,hc,c⟩ := hp.flux_bound H S M X
  refine ⟨C,hc,fun F hf r hr hr' k m A B ha hb => ?_⟩
  let v := Stratified.displacement e (φ.mean H F r)
  have f : Continuous v := (smooth_displacement H (φ.smooth_at_scale H hf hr)).continuous
  rw [rate,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (1 : G) 2) ?_]
  · refine mixed_bound (square_on_ball (D := D) f.norm 2)
      (square_on_ball (D := D) (normalError_cont φ H hf hr) 2) ha hb (by positivity) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x h
    rw [← φ.normal_time H hf hr x]
    exact c r hr hr' _ _ _ _ _ (hx x (ball_subset_closedBall h)) (k x h) (m x)
      (φ.normal_space H hf hr x) _ (le_max_left _ _) (le_max_right _ _)
  · intro x h
    have off : x ∉ tsupport ζ.val := fun a => h (hz.support a)
    simp only [fluxError,flux_off ζ x off,map_zero,sub_zero]

include hp hz hw hR hS in
theorem red_scale (K : ℝ≥0) :
    ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ U, T ≤ U → ∀ B : G ≃ G, LipschitzWith K B →
      (∀ y ∈ closedBall (1 : G) (2+R), ‖Stratified.displacement e B y‖ ≤ S) →
      ∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖rate φ H ζ P B r‖ ≤ C*r*(energy H μ B U +
        Real.sqrt (logMass μ e B (2+R)) * Real.sqrt (energy H μ B U)) := by
  obtain ⟨T,M,E,ht,_,he,h⟩ := normal_estimate φ H K
  obtain ⟨A,W,_,hw',d⟩ := displacement_estimate φ H hw hR hS
  obtain ⟨C,hc,c⟩ := rate_bound φ H hp hz A M
  refine ⟨T,C*(E + Real.sqrt W*Real.sqrt E),ht,by positivity,fun U hu B hf k r hr hr' => ?_⟩
  obtain ⟨b,e1⟩ := h U hu B hf r hr hr'
  obtain ⟨a,e2⟩ := d B hf.continuous k r hr hr'
  refine (c B hf.continuous r hr hr' a (fun x => (b x).1) _ _ e2 e1).trans ?_
  rw [Real.sqrt_mul hw',Real.sqrt_mul he]
  have en := energy_nonneg H μ B U
  have t : 0 ≤ Real.sqrt W * Real.sqrt E := by positivity
  calc
    _ = C*r*(E * energy H μ B U + (Real.sqrt W * Real.sqrt E) *
        (Real.sqrt (logMass μ e B (2+R)) * Real.sqrt (energy H μ B U))) := by ring
    _ ≤ C*r*((E + Real.sqrt W*Real.sqrt E) * energy H μ B U +
        (E + Real.sqrt W*Real.sqrt E) *
        (Real.sqrt (logMass μ e B (2+R)) * Real.sqrt (energy H μ B U))) := by
          gcongr
          · exact le_add_of_nonneg_right t
          · exact le_add_of_nonneg_left he
    _ = _ := by ring

end QINilpotent.PaperII.Cartan
