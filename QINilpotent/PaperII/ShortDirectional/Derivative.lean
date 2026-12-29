module

public import QINilpotent.PaperII.ShortDirectional.Moment

/-! Differentiating a moment in its assigned direction. The cofactor pairs with the derivative of the reading, which vanishes on the selected set. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Complex Stratified Admissible Fibres Area Short
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s : Set G} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : G → E} {S : Type*} (l : S → (E →L[ℝ] ℝ)) (n : ℕ)
    (h : AreaMap H μ F s) (a : LocallyLipschitz g)

include h a in
theorem derivative (t : S) (v : V) (w : Law H μ F s)
    (b : ∀ᵐ z ∂μ, z ∈ s → l t (diff e i g z (H.cofactorField F v z)) = 0) :
    horizontal (stratifiedLaw H) univ i v (moment l n h a (point l n t)) = 0 := by
  let k := fun y : ℝ => (y : ℂ)^n
  have sm : ContDiff ℝ 1 k := ofRealCLM.contDiff.pow _
  have q := (l t).lipschitzWith.locallyLipschitz.comp a
  have u := sm.locallyLipschitz.comp q
  apply LinearMap.ext
  intro φ
  rw [Weak.horizontal,LinearMap.comp_apply,weakField_apply,moment_apply]
  change -(∫ y, Weak.field e (i v) φ.val y • fibreSum e D F s (k ∘ l t ∘ g) y ∂μ) = 0
  rw [← h.parts w φ u v]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem h.measurable,ae_restrict_of_ae b,ae_restrict_of_ae h.regular,
    ae_restrict_of_ae (Admissible.chain H μ a (l t).differentiable),
    ae_restrict_of_ae (Admissible.chain H μ q (sm.differentiable one_ne_zero))] with x m z r e₁ e₂
  rw [signed_relative H _ v (r m),e₂,LinearMap.comp_apply,e₁,
    (l t).fderiv,LinearMap.comp_apply]
  change φ.val (F x) • fderiv ℝ k _ (l t (diff e i g x (H.cofactorField F v x))) = 0
  rw [z m,map_zero,smul_zero]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [IsIsometricSMul G G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem power_cost {A : ℝ} (p : ∀ x, ‖g x‖ ≤ A) (t : S) :
    Cost 0 ((point l n t).val ∘ g) := by
  refine Cost.bounded (C := (‖l t‖ * A)^n) (fun x => ?_)
  change ‖(l t (g x) : ℂ)^n‖ ≤ _
  rw [norm_pow,norm_real]
  exact pow_le_pow_left₀ (norm_nonneg _) (((l t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (p _) (norm_nonneg _))) _

end QINilpotent.PaperII.ShortDirectional
