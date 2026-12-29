module

public import QINilpotent.PaperII.ShortArea.Global

/-! The absolute norm of a signed pushforward is bounded by the mass before projection. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Fibres Crossing Area
open Complex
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
    {s W U : Set G} {a : ℝ}
    {K₀ : Set G} {r b : G → ℝ}
    {b' : G → ℂ}

theorem mass_scalar (a : ℝ) (z : ℂ) : ‖z‖ * sign a * a = ‖a • z‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  rcases lt_trichotomy a 0 with p|rfl|p
  · rw [Crossing.sign_neg p,abs_of_neg p]; ring
  · simp
  rw [Crossing.sign_pos p,abs_of_pos p]; ring

theorem mass_sign (a : ℝ) (z : ℂ) : ‖z‖ * sign a * sign a = ‖sign a • z‖ := by
  rcases lt_trichotomy a 0 with p|rfl|p
  · simp [Crossing.sign_neg p]
  · simp [sign]
  simp [Crossing.sign_pos p]

include H in
theorem norm_weight (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, x ∈ s → signed e D F x ≠ 0) (m : MeasurableSet s) (k : IsCompact (closure s))
    (v : AEStronglyMeasurable b' μ) (t : IntegrableOn (fun x => signed e D F x • b' x) s μ) :
    (∫ y, ‖fibreSum e D F s b' y‖ ∂μ) ≤ ∫ x in s, ‖signed e D F x • b' x‖ ∂μ := by
  let c := fun x => ‖b' x‖ * sign (signed e D F x)
  have f := (signed_local H μ l).aestronglyMeasurable
  have n : AEStronglyMeasurable c μ :=
    v.norm.mul (f.aemeasurable.div f.aemeasurable.norm).aestronglyMeasurable
  have u : IntegrableOn (fun x => c x * signed e D F x) s μ := by
    simp only [c,mass_scalar]; exact t.norm
  obtain ⟨p,q⟩ := real_weight (H := H) l j m k n u
  simp only [c,mass_scalar,mass_sign] at p q
  rw [q]
  refine integral_mono_ae (complex_weight (H := H) l j m k v t).1.norm p ?_
  filter_upwards [finite_regular (H := H) l j m k] with y hy
  let : Fintype (preimages F s y) := hy.fintype
  simp only [fibreSum,Area.total,tsum_fintype]
  exact norm_sum_le _ _

theorem AreaMap.norm_on_compact (h : AreaMap H μ F s) (cp : IsCompact K₀)
    (m : AEStronglyMeasurable b' μ)
    (t : IntegrableOn (fun x => signed e D F x • b' x) (s ∩ F ⁻¹' K₀) μ) :
    (∫ y in K₀, ‖fibreSum e D F s b' y‖ ∂μ) ≤
      ∫ x in s ∩ F ⁻¹' K₀, ‖signed e D F x • b' x‖ ∂μ := by
  have k := h.growth.compact D h.lip.continuous cp
  have a := norm_weight (H := H) (s := s ∩ F ⁻¹' K₀) h.lip (h.regular.mono fun _ a b => a b.1)
    (h.measurable.inter k.measurableSet)
    (k.of_isClosed_subset isClosed_closure (closure_minimal inter_subset_right k.isClosed)) m t
  rw [indicator] at a
  simpa only [norm_indicator_eq_indicator_norm, integral_indicator cp.measurableSet] using a

end QINilpotent.PaperII.Short
