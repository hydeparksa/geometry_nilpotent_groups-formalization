module

public import QINilpotent.PaperI.EstimateEnergy.TimeWeak
public import QINilpotent.PaperI.EstimateRockland.Grading
public import QINilpotent.PaperII.Average.Translation

/-!
# Translated tests at a fixed dilation

Use a fixed compact kernel and precompose the orthogonal action by the
dilation. Differentiating a translated average then costs the norm of
a conjugated direction at scale one.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Cuts OrthogonalAction

universe u

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} (hS : S.Strong) (A : GradedScale e)

/-- Act by the dilation of the group element, retaining the original
kernel and Haar measure in all averages. -/
noncomputable def scaledAction (hS : S.Strong) (A : GradedScale e) (r : ℝ) : OrthogonalAction G E where
  act := S.T.comp (A.hom r)
  norm g f := S.norm (A.hom r g) f
  cont f := (hS f).comp (A.hom_continuous r)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [IsTopologicalGroup G] [IsInvInvariant μ] [SecondCountableTopology G]
    [CompleteSpace E] (law : smoothLaw e)

include law in
theorem average_deriv (φ : Kernel e) (f : E) (g : G) {X : L} {a : ℕ} {r : ℝ}
    (hr : 0 < r) (hx : A.act r X = r^a • X) :
    ∃ p, S.HasD e X ((scaledAction hS A r).act g⁻¹
        ((scaledAction hS A r).average μ φ f)) p ∧
      ‖p‖ ≤ variation μ φ * ‖e.Ad g X‖ * ‖f‖ / r^a := by
  let ρ := scaledAction hS A r
  let V := (r^a)⁻¹ • e.Ad g X
  have eq (s : ℝ) (v : E) :
      ρ.act g⁻¹ (ρ.act (e.exp (s • V)) v) = S.T (e.exp (s • X)) (ρ.act g⁻¹ v) := by
    have d : ρ.act (e.exp (s • ((r^a)⁻¹ • X))) = S.T (e.exp (s • X)) := by
      change S.T (A.hom r _) = _
      rw [A.hom_exp,map_smul (A.act r),map_smul (A.act r),hx,inv_smul_smul₀ (pow_pos hr a).ne']
    rw [← ρ.mul,← d,← ρ.mul]
    have k : s • V = e.Ad g (s • ((r^a)⁻¹ • X)) := by rw [map_smul,map_smul]
    rw [k,e.exp_Ad,← mul_assoc,inv_mul_cancel_left]
  have dy := ρ.deriv_avg μ law φ f V 0
  have dv := (ρ.act g⁻¹).hasFDerivAt.comp_hasDerivAt (0:ℝ) dy
  simp only [Function.comp_def,eq,zero_smul,e.zero,ρ.one] at dv
  refine ⟨_,dv,?_⟩
  rw [ρ.norm]
  apply (ρ.young μ (diff law V φ) f).trans
  apply (mul_le_mul_of_nonneg_right (cost_diff μ law φ V) (norm_nonneg f)).trans_eq
  unfold V
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (r^a)⁻¹)]
  ring

include law in
/-- Uniform test bounds for all translations in a time interval. The
constant is independent of the radius, the action and the vector. -/
theorem average_tests {ι : Type*} (I : Finset ι) (X : ι → L) (Y : L)
    (φ : Kernel e) (a : ℕ) {c : ℝ} (hc : 0 < c)
    (hx : ∀ r > 0, ∀ j ∈ I, A.act r (X j) = r^a • X j)
    (hy : ∀ r > 0, A.act r Y = r^(a*2) • Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E) (t : ℝ), 0 < t →
      let v := (scaledAction hS A (c*t)).average μ φ f
      ‖v‖ ≤ C * ‖f‖ ∧
      ∀ z : ℝ, |z| ≤ t^(a*2) → ∀ j ∈ I, ∃ p,
        S.HasD e (X j) (S.T (e.exp (z • Y))⁻¹ v) p ∧ ‖p‖ ≤ C * ‖f‖ / t^a := by
  let R := (c^(a*2))⁻¹
  have cont : Continuous (fun z : ℝ => e.Ad (e.exp (z • Y))) :=
    (ExpChart.smooth_Ad law).continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn cont.continuousOn
  let B := ∑ j ∈ I, ‖X j‖
  let C := max (cost μ φ) (variation μ φ * (|M| * B) / c^a)
  have hc' : cost μ φ ≤ C := le_max_left _ _
  refine ⟨C,(cost_nonneg _ _).trans hc',fun f t ht => ?_⟩
  let ρ := scaledAction hS A (c*t)
  refine ⟨(ρ.young μ φ f).trans (mul_le_mul_of_nonneg_right hc' (norm_nonneg _)),?_⟩
  intro z hz j hj
  let u := z/(c*t)^(a*2)
  have hu : u ∈ Icc (-R) R := by
    refine abs_le.mp ?_
    unfold u R
    rw [abs_div,abs_of_pos (by positivity : 0 < (c*t)^(a*2)),div_le_iff₀ (by positivity),
      mul_pow,inv_mul_cancel_left₀ (by positivity)]
    exact hz
  let g := e.exp (u • Y)
  have hg : A.hom (c*t) g = e.exp (z • Y) := by
    unfold g u
    rw [A.hom_exp,map_smul (A.act _),hy _ (by positivity),smul_smul,div_mul_cancel₀ _ (by positivity)]
  have he : S.T (e.exp (z • Y))⁻¹ = ρ.act g⁻¹ := by rw [← hg,← map_inv]; rfl
  have hv : ‖e.Ad g (X j)‖ ≤ |M| * B := by
    apply ((e.Ad g).le_opNorm _).trans
    exact mul_le_mul ((hM u hu).trans (le_abs_self _))
      (Finset.single_le_sum (f := fun i => ‖X i‖) (fun _ _ => norm_nonneg _) hj)
      (norm_nonneg _) (abs_nonneg _)
  obtain ⟨p,hp,h⟩ := average_deriv hS A μ law φ f g (mul_pos hc ht) (hx _ (mul_pos hc ht) j hj)
  rw [he]
  refine ⟨p,hp,h.trans ?_⟩
  have hφ := variation_nonneg μ φ
  rw [mul_pow,← div_div, mul_div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hφ)
    (by positivity)).trans (le_max_right _ _)

end QINilpotent.PaperI.Estimates.Heat.Energy
