module

public import QINilpotent.PaperI.ReturnTest.Profile

/-! Normalised dilation preserves the reproducing property. Adjacent
profiles cancel to the prescribed order, even after a right derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} {H : Stratified e δ i c}
    {φ ψ : Kernel e} {m : ℕ}
variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ξ : Measure L} [IsAddHaarMeasure ξ]

section Rescale

variable (σ : DyadicLaw G) (r : ℤ)

noncomputable def resize (φ : Kernel e) : Kernel e :=
  ⟨fun g => σ.factor e r * φ.val (σ.act (-r) g),
    by
      have t := (value_smooth φ).comp (σ.linear e (-r)).contDiff
      exact ContDiff.mul contDiff_const (by
        simpa only [Function.comp_def,value,σ.linear_exp] using t),
    ((test_compact φ).comp_homeomorph (σ.homeo (-r))).mul_left,subset_univ _⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem resize_val (φ : Kernel e) (g : G) :
    (resize σ r φ).val g = σ.factor e r * φ.val (σ.act (-r) g) := rfl

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem resize_weight (φ : Kernel e) :
    weight (resize σ r φ) = σ.expand e r (weight φ) := rfl

omit [IsTopologicalGroup G] in
theorem resize_chart (ξ : Measure L) [IsAddHaarMeasure ξ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Kernel e) (p : L → E) :
    (∫ x, value (resize σ r φ) x • p x ∂ξ) = ∫ x, value φ x • p (σ.linear e r x) ∂ξ :=
  σ.expand_chart e ξ r (weight φ) p

omit [IsTopologicalGroup G] in
theorem resize_unit (ξ : Measure L) [IsAddHaarMeasure ξ] (φ : Kernel e) :
    mass ξ (resize σ r φ) = mass ξ φ := by
  simpa only [smul_eq_mul,mul_one] using! resize_chart σ r ξ φ (fun _ => (1 : ℝ))

omit [IsTopologicalGroup G] in
theorem Profile.resize (h : Profile ξ m φ) : Profile ξ m (Returns.resize σ r φ) := by
  refine ⟨(resize_unit σ r ξ φ).trans h.unit,fun p hp => ?_⟩
  rw [resize_chart]
  have q := h.eval _ (affine_poly hp 0 (σ.linear e r).toLinearMap)
  simpa only [zero_add,map_zero,ContinuousLinearMap.coe_coe] using q

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem resize_reflect (φ : Kernel e) :
    resize σ r (OrthogonalAction.reflect φ) = OrthogonalAction.reflect (resize σ r φ) := by
  apply Subtype.ext
  funext g
  simp only [resize_val,OrthogonalAction.reflect_val,map_inv (σ.act _)]

end Rescale

omit [IsTopologicalGroup G] in
theorem Profile.difference (h : Profile ξ m φ) (k : Profile ξ m ψ) :
    Cancels ξ m (φ-ψ) := by
  intro p hp
  change density ξ hp.smooth.continuous (φ-ψ) = 0
  rw [map_sub,show density ξ hp.smooth.continuous φ = p 0 from h.eval p hp,
    show density ξ hp.smooth.continuous ψ = p 0 from k.eval p hp,sub_self]

theorem cancel_diff (H : Stratified e δ i c) (x : L)
    (h : Cancels ξ (c*(m-1)+1) φ) : Cancels ξ m (diff (stratifiedLaw H) x φ) :=
  (((h.reflect.words H).anyField H x).ordinary H (by omega)).reflect

theorem profile_diff (H : Stratified e δ i c) (x : L)
    (h : Profile ξ (c*(m-1)+1) φ) (σ : DyadicLaw G) (r : ℤ) :
    Cancels ξ m (diff (stratifiedLaw H) x (φ-resize σ r φ)) :=
  cancel_diff H x (h.difference (h.resize σ r))

end QINilpotent.PaperI.Returns
