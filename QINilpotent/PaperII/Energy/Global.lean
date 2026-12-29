module

public import QINilpotent.PaperII.Energy.Conjugates

/-! Descend the central filtration. Every commutator becomes a
period of the first projection. Thus every conjugate of a translation
is a translation and the original map is affine. -/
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

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem all_swaps (rigid : ∀ y, (∀ x, swapFactor x y ∈ periods (H.horizontal.p ∘ B)) →
    ∃ z, ∀ x, shift B y x = z * x) (hf : LipschitzWith K B) (y x : G) :
    swapFactor x y ∈ periods (H.horizontal.p ∘ B) := by
  let N := periods (H.horizontal.p ∘ B)
  have cn : IsClosed (N : Set G) := periods_closed (H.horizontal.cont.comp hf.continuous)
  have ci : IsClosed ((⊤ : Subgroup G) : Set G) := isClosed_univ
  have deep (v : L) (hv : v ∈ H.triangular.stage (0+1)) (h : inLie e ⊤ v) : inLie e N v := by
    refine H.grading.induction ci cn (fun _ _ _ _ => Subgroup.mem_top _) ?_ le_rfl hv h
    intro j hj a _ ha _ swap t
    have sc : powerScale D (j+1) (e.exp (t • a)) := by
      apply powerScale.of_exp
      intro r hr
      rw [H.grading.action _ hr,map_smul,ha r hr,smul_comm]
    exact vertical_period H (by omega) hf sc (swap t)
      (rigid _ (swap t))
  obtain ⟨v,rfl⟩ := e.exp.surjective y
  have hv : v ∈ H.triangular.stage 0 := H.base v
  exact N.normalCore_le (H.grading.swap_core ci cn deep hv (fun _ => Subgroup.mem_top _) x)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V] in
include H in
theorem affine_of_translations (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (h : ∀ y, ∃ z, ∀ x, shift B y x = z * x) : gradedAffine D B := by
  let f := B.trans (Equiv.mulLeft (B 1)⁻¹)
  have mul (y x : G) : f (y*x) = f y * f x := by
    obtain ⟨z,hz⟩ := h y
    have eq (a : G) : B (y*a) = z * B a := by
      simpa only [shift,Equiv.symm_apply_apply] using hz (B a)
    have ey := eq 1
    rw [mul_one] at ey
    change (B 1)⁻¹ * B (y*x) = (B 1)⁻¹ * B y * ((B 1)⁻¹ * B x)
    rw [eq,ey]
    group
  let A : G ≃* G := { f with map_mul' := mul }
  have lip : LipschitzWith (1*K) A := (isometry_mul_left (B 1)⁻¹).lipschitzWith.comp hf
  obtain ⟨_,lift⟩ := H.hom_lift (A := A.toMonoidHom) lip
  have inv : Continuous A.symm :=
    hi.continuous.comp (isometry_mul_left ((B 1)⁻¹)⁻¹).continuous
  exact ⟨A,⟨lip.continuous,inv,H.hom_graded lift⟩,fun x => (mul_inv_cancel_left _ _).symm⟩

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem affine_of_conjugates (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (rigid : ∀ y, (∀ x, swapFactor x y ∈ periods (H.horizontal.p ∘ B)) →
      ∃ z, ∀ x, shift B y x = z * x) : gradedAffine D B :=
  affine_of_translations H hf hi fun y => rigid y (all_swaps H rigid hf y)

theorem global_of_bounded (rigid : boundedRigidity μ H.horizontal) : globalAffinity D := by
  intro B k l hf hi
  exact affine_of_conjugates H hf hi (transfer_translation H μ rigid hf hi)

end QINilpotent.PaperII.Energy
