module

public import QINilpotent.PaperII.Variation.Error

/-! The contact error has the product bound from red:variation.
The constant may depend on the test and on the direction but is
uniform over the original maps. -/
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

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem defect_bound (S : ℝ) (v : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : G → G) (x : G), ‖Stratified.displacement e F x‖ ≤ S →
      ‖defect H F v x‖ ≤ C * (‖Stratified.displacement e F x‖ * ‖Energy.gradient H F x‖) := by
  obtain ⟨B,hb,b⟩ := psi_bound H S
  let I := i.toContinuousLinearMap
  refine ⟨B*‖I‖*‖v‖,by positivity,fun F x hx => ?_⟩
  let A := Energy.gradient H F x
  let k := Stratified.displacement e F x
  have d := (I.le_opNorm (A v)).trans (mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _))
  refine (((e.psi k - ContinuousLinearMap.id ℝ L).le_opNorm _).trans
    (mul_le_mul (b k hx).2 d (norm_nonneg _) (by positivity))).trans_eq ?_
  unfold k A
  ring

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ L] in
include D in
theorem mass_mono (e : ExpChart G L) (hf : Continuous F) :
    Monotone (logMass μ e F) := by
  have h : Continuous (Stratified.displacement e F) :=
    e.exp.symm.continuous.comp (continuous_id.inv.mul hf)
  exact fun _ s hle => integral_mono_measure (Measure.restrict_mono (ball_subset_ball hle) le_rfl)
    (ae_of_all _ fun _ => sq_nonneg _) (square_on_ball (D := D) h.norm s).integrable_sq

theorem energy_mono (hf : LocallyLipschitz F) : Monotone (energy H μ F) :=
  fun _ s hle => integral_mono_measure (Measure.restrict_mono (ball_subset_ball hle) le_rfl)
    (ae_of_all _ fun _ => sq_nonneg _) (integrable_sq H μ hf s)

theorem tested_bound (S : ℝ) (ζ : Test e (ball (1 : G) 2)) (v : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R U : ℝ, 2 ≤ R → 2 ≤ U →
      ∀ F : G → G, LocallyLipschitz F →
      (∀ y ∈ closedBall (1 : G) R, ‖Stratified.displacement e F y‖ ≤ S) →
      ‖∫ x, ζ.val x • defect H F v x ∂μ‖ ≤
        C * (Real.sqrt (logMass μ e F R) * Real.sqrt (energy H μ F U)) := by
  obtain ⟨B,hb,b⟩ := defect_bound H S v
  obtain ⟨X,hx⟩ := (compact_ball_one D 2).exists_bound_of_continuousOn (test_cont ζ).continuousOn
  refine ⟨|X| * B,by positivity,fun R U hR hU F hf k => ?_⟩
  let f := fun y => ‖Stratified.displacement e F y‖
  let g := fun y => ‖Energy.gradient H F y‖
  have mf : MemLp f 2 (μ.restrict (ball (1 : G) 2)) :=
    square_on_ball (D := D) (H.displacement_local hf).continuous.norm 2
  have mg : MemLp g 2 (μ.restrict (ball (1 : G) 2)) :=
    (memLp_two_iff_integrable_sq
      (gradient_field H μ hf).measurable.restrict.norm).mpr (integrable_sq H μ hf _)
  have bd := product_bound mf mg (mass_mono (D := D) μ e hf.continuous hR)
    (energy_mono H μ hf hU)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (1 : G) 2) ?_]
  · have m : Integrable (fun x => f x * g x) (μ.restrict (ball (1 : G) 2)) := mf.integrable_mul mg
    refine (norm_integral_le_of_norm_le (m.const_mul (|X| * B)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x h
      rw [norm_smul,mul_assoc]
      exact mul_le_mul ((hx x (ball_subset_closedBall h)).trans (le_abs_self _))
        (b F x (k x (ball_subset_closedBall (ball_subset_ball hR h)))) (norm_nonneg _) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left bd (by positivity)
  · intro x h
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ζ.val from
      fun a => h (test_support ζ a)),zero_smul]

end QINilpotent.PaperII.Variation
