module

public import QINilpotent.PaperII.Paths.Relative

/-! Pointwise estimates for relative displacements. The first is for
the normalised maps at all positive scales. The second, with the
first layer removed, only involves the original displacement. -/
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

include H in
theorem line_pansu (hf : LocallyLipschitz F) (hr : 0 < r) (z : G) (v : V) :
    ∀ᵐ g ∂μ, ∀ᵐ t : ℝ, pansuAt D F (g * D.δ r (z * e.exp (t • i v))) :=
  parallel_ae ((D.continuous hr).comp (continuous_const.mul
    (e.exp.continuous.comp (continuous_id.smul continuous_const)))).measurable (H.ae_pansu μ hf)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem relative_bounds (K : ℝ≥0) (a T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : G ≃ G), LipschitzWith K B →
      ∀ r : ℝ, 0 < r → ∀ g y : G, y ∈ ball (1 : G) T → ∀ v : V, ‖v‖ ≤ a →
      let k := relativeLog e D B r g y
      let S := gradient H B (g * D.δ r y)
      let d := Stratified.contactValue e (i v) k (i (S v))
      ‖d‖^2 ≤ C * (‖k‖^2 + ‖S‖^2) ∧ ‖d - i (S v)‖^2 ≤ C * ‖k‖^2 := by
  obtain ⟨R,_,hb⟩ := based_bound (D := D) e K T
  obtain ⟨S,_,hs⟩ := gradient_bound H K
  obtain ⟨C,hC,h⟩ := contact_bounds H R a S
  refine ⟨C,hC,fun B hf r hr g y hy v hv => h _ _ _ ?_ hv (hs _ hf _)⟩
  exact hb _ (rescale_lip D hf g hr) (rescale_one D B g r) y (ball_subset_closedBall hy)

theorem relative_control (K : ℝ≥0) (a T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : G ≃ G), LipschitzWith K B → ∀ r : ℝ, 0 < r →
      PathControl μ H.horizontal (relativeLog e D B r) (fun g => ‖gradient H B g‖^2)
        r a T C C := by
  obtain ⟨C,hC,h⟩ := relative_bounds H K a T
  refine ⟨C,hC,fun B hf r hr => ⟨relative_start _ _ _ _,
    fun y => (relative_cont e D hf.continuous hr).comp (continuous_id.prodMk continuous_const),
    fun g => H.displacement_local (rescale_lip D hf g hr).locallyLipschitz,?_⟩⟩
  intro z v hv
  filter_upwards [line_pansu H μ hf.locallyLipschitz hr z v] with g hg
  filter_upwards [hg] with t ht
  intro y hy
  refine ⟨_,relative_contact H hf hr ht,(h B hf r hr g y hy v hv).1.trans ?_⟩
  rw [mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hC) _

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem split_relative (F : G → G) (g y : G) :
    ‖relativeLog e D F 1 g y‖^2 ≤ 2 * ‖higherLog H F g y‖^2 +
      4 * ‖i.toContinuousLinearMap‖^2 * (‖H.offset F g‖^2 + ‖H.offset F (g*y)‖^2) := by
  let u := H.offset (rescale D F g 1) y
  have b := sq_add (higherLog H F g y) (i u)
  have eq : higherLog H F g y + i u = relativeLog e D F 1 g y := sub_add_cancel _ _
  rw [eq,mul_add] at b
  refine b.trans (add_le_add_right ?_ _)
  have h : ‖u‖^2 ≤ 2 * (‖H.offset F (g*y)‖^2 + ‖H.offset F g‖^2) := by
    rw [show u = _ from relative_offset H F g y]
    exact sq_sub _ _
  have s := pow_le_pow_left₀ (norm_nonneg _) (i.toContinuousLinearMap.le_opNorm u) 2
  rw [mul_pow] at s
  refine (mul_le_mul_of_nonneg_left (s.trans
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

theorem higher_control (K : ℝ≥0) (a T : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (B : G ≃ G), LipschitzWith K B →
      PathControl μ H.horizontal (higherLog H B) (fun g => ‖H.offset B g‖^2)
        1 a T A C := by
  obtain ⟨C,hC,h⟩ := relative_bounds H K a T
  refine ⟨C*2,C*(4*‖i.toContinuousLinearMap‖^2),by positivity,by positivity,fun B hf =>
    ⟨?_,?_,?_,?_⟩⟩
  · intro g
    simp [higherLog,relative_start,Stratified.offset,rescale_one]
  · intro y
    have hu := (H.offset_local hf.locallyLipschitz).continuous
    simp only [higherLog,relative_offset H]
    exact ((relative_cont e D hf.continuous zero_lt_one).comp
      (continuous_id.prodMk continuous_const)).sub (i.continuous_of_finiteDimensional.comp
        ((hu.comp (continuous_id.mul continuous_const)).sub hu))
  · intro g
    have h := (rescale_lip D hf g zero_lt_one).locallyLipschitz
    exact (H.displacement_local h).sub
      (i.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp (H.offset_local h))
  · intro z v hv
    filter_upwards [line_pansu H μ hf.locallyLipschitz zero_lt_one z v] with g hg
    filter_upwards [hg] with t ht
    intro y hy
    have d := relative_contact H hf zero_lt_one ht
    have du := relative_deriv H zero_lt_one ht
    refine ⟨_,d.sub (i.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ du),
      (h B hf 1 zero_lt_one g y hy v hv).2.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (split_relative H B g y) hC).trans_eq ?_
    rw [delta_one H,mul_add,← mul_assoc,← mul_assoc]

end QINilpotent.PaperII.Energy
