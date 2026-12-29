module

public import QINilpotent.PaperII.Cartan.Linearisation

/-! A quadratic bound for the remainder at fixed positive width.
The first-order contribution of the inner derivation vanishes, and
the correction to the logarithmic differential costs a product. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree Forms Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    {F : G → G} {k : G → L} {ζ : Kernel e}
    {P : (L →L[ℝ] L) → ℝ} (hp : HomologyTest e D P)

include H hp
omit [MeasurableSpace G] [BorelSpace G] in
theorem HomologyTest.quadratic (z : P (ContinuousLinearMap.id ℝ L) = 0) (S M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : G → G, smoothMap e F → ∀ x : G,
      ‖Stratified.displacement e F x‖ ≤ S → ‖jacobian e F x‖ ≤ M →
      ‖P (jacobian e F x) - fderiv ℝ P (ContinuousLinearMap.id ℝ L)
          (gradient e (Stratified.displacement e F) x)‖ ≤
        C * (‖Stratified.displacement e F x‖^2 +
          ‖jacobian e F x - ContinuousLinearMap.id ℝ L‖^2) := by
  obtain ⟨B,hb,b⟩ := hp.d_bound M
  obtain ⟨Y,hy,y⟩ := Energy.psi_bound H S
  let I := ContinuousLinearMap.id ℝ L
  let a := fderiv ℝ P I
  refine ⟨B + ‖a‖*Y,by positivity,fun F hf x hx hj => ?_⟩
  let J := jacobian e F x
  let k := Stratified.displacement e F x
  have b1 : ‖P J - a (J-I)‖ ≤ B * ‖J-I‖^2 := by
    simpa only [z,sub_zero] using! (b J hj).2
  have b2 : ‖a ((e.psi k - I).comp (J-I))‖ ≤ ‖a‖*Y * (‖k‖^2+‖J-I‖^2) := by
    have d := ((e.psi k - I).opNorm_comp_le (J-I)).trans
      (mul_le_mul_of_nonneg_right (y k hx).2 (norm_nonneg _))
    refine ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left d (norm_nonneg _))).trans ?_
    rw [← mul_assoc,← mul_assoc,mul_assoc (‖a‖ * Y)]
    gcongr
    nlinarith [sq_nonneg (‖k‖ - ‖J-I‖)]
  have eq : a (gradient e (Stratified.displacement e F) x) =
      a (J-I) + a ((e.psi k - I).comp (J-I)) := by
    have add : (e.psi k).comp (J-I) = J-I + (e.psi k - I).comp (J-I) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply,add_apply,_root_.sub_apply,
        I,ContinuousLinearMap.id_apply]
      abel
    rw [log_gradient H hf,map_add,show a (e.ad k) = 0 from hp.inner H k,zero_add,← map_add,← add]
  change ‖P J - a _‖ ≤ _ * (‖k‖^2 + ‖J-I‖^2)
  rw [eq,← sub_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (b1.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg _)) hb)) b2)

end QINilpotent.PaperII.Cartan
