module

public import QINilpotent.PaperII.Decay.Vanishing

/-! Separate the term controlled by finitely many moments from the
quadratic remainder. Only the latter may depend on the test. -/
@[expose] public section
namespace QINilpotent.PaperII.Decay
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Cartan Variation
open scoped ContDiff



theorem interpolation {ι X Y V : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : X →ₗ[ℝ] Y) (T : ι → X →ₗ[ℝ] V) (w : ι → ℝ)
    (b : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖T j x‖ ≤ C * Real.sqrt (w j))
    (h : ∀ x, m x = 0 → ∃ D : ℝ, 0 ≤ D ∧ ∀ j, ‖T j x‖ ≤ D * w j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ D : ℝ, 0 ≤ D ∧ ∀ j,
      ‖T j x‖ ≤ C * ‖m x‖ * Real.sqrt (w j) + D * w j := by
  obtain ⟨R,hr⟩ := m.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr m.surjective_rangeRestrict)
  let v := Module.finBasis ℝ (LinearMap.range m)
  choose C hc bd using fun d => b (R (v d))
  let a := fun d => (v.coord d).toContinuousLinearMap
  have est (y : LinearMap.range m) (j : ι) :
      ‖T j (R y)‖ ≤ (∑ d, ‖a d‖ * C d) * ‖y‖ * Real.sqrt (w j) := by
    conv_lhs => rw [← v.sum_repr y]
    simp only [_root_.map_sum,map_smul,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [norm_smul,mul_right_comm (‖a d‖) (C d),mul_assoc (‖a d‖ * ‖y‖)]
    exact mul_le_mul ((a d).le_opNorm y) (bd d j) (norm_nonneg _) (by positivity)
  refine ⟨∑ d, ‖a d‖ * C d,Finset.sum_nonneg fun d _ => mul_nonneg (norm_nonneg (a d)) (hc d),fun x => ?_⟩
  let y := m.rangeRestrict x
  have eq : m (x - R y) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hr y)).symm
  obtain ⟨D,hd,d⟩ := h (x - R y) eq
  refine ⟨D,hd,fun j => ?_⟩
  calc
    ‖T j x‖ = ‖T j (R y) + T j (x - R y)‖ := by rw [map_sub,add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (est y j) (d j))

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {S A U : ℝ}

open Energy

omit [SecondCountableTopology G] in
theorem test_uniform (S U : ℝ) (ha : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : Test e (ball (1 : G) 2), ∀ B : ℝ, 0 ≤ B →
      (∀ x ∈ closedBall (1 : G) 2, ‖ζ.val x‖ ≤ B) → ∀ j : CentredMap H μ S A U,
        ‖observable H μ j.val j.property.1 ζ‖ ≤ C * B * Real.sqrt (energy H μ j.val U) := by
  let s := ball (1 : G) 2
  have : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt ((compact_ball_one D 2).measure_lt_top)⟩
  let l := H.first.toContinuousLinearMap
  refine ⟨‖l‖ * (Real.sqrt ((μ.restrict s).real univ) * Real.sqrt A),by positivity,
    fun ζ B hb b j => ?_⟩
  let k := Stratified.displacement e j.val
  have m : MemLp (fun x => ‖k x‖) 2 (μ.restrict s) :=
    square_on_ball (D := D) (H.displacement_local j.property.1).continuous.norm 2
  have z := product_bound (memLp_const (μ := μ.restrict s) (p := 2) (1 : ℝ)) m le_rfl j.property.2.2
  simp only [one_mul,one_pow,integral_const,smul_eq_mul,mul_one,Real.sqrt_mul ha] at z
  change ‖l (∫ x, ζ.val x • k x ∂μ)‖ ≤ _
  refine (l.le_opNorm _).trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) ?_]
  · have h := (m.integrable (by norm_num)).const_mul B
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le h ?_) (norm_nonneg l)).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (b x (ball_subset_closedBall hx)) (norm_nonneg _)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z hb)
        (norm_nonneg l)).trans (by ring_nf; exact le_rfl)
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ζ.val from
      fun a => hx (test_support ζ a)),zero_smul]

theorem moment_estimate (hs : H.tensor.first = ⊥) (S : ℝ) (ha : 0 ≤ A) (hu : 2 ≤ U) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ζ : Test e (ball (1 : G) 2), ∃ T : ℝ, 0 ≤ T ∧
      ∀ j : CentredMap H μ S A U,
        ‖observable H μ j.val j.property.1 ζ‖ ≤
          C * ‖moments μ e _ n ζ‖ * Real.sqrt (energy H μ j.val U) + T * energy H μ j.val U := by
  obtain ⟨n,d⟩ := vanishing H μ hs S ha hu
  obtain ⟨C,hc,h⟩ := test_uniform H μ S U ha
  refine ⟨n,interpolation (moments μ e _ n) (fun j : CentredMap H μ S A U =>
    observable H μ j.val j.property.1) (fun j => energy H μ j.val U) (fun ζ => ?_) d⟩
  obtain ⟨B,hb⟩ := (compact_ball_one D 2).exists_bound_of_continuousOn (test_cont ζ).continuousOn
  exact ⟨C*|B|,by positivity,h ζ |B| (abs_nonneg _) fun x hx => (hb x hx).trans (le_abs_self B)⟩

end QINilpotent.PaperII.Decay
