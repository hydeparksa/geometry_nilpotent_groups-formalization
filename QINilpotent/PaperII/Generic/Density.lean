module

public import QINilpotent.PaperII.Generic.Path

/-! A generic non-vanishing test on a connected group. Work on its
linear Lie algebra with additive Haar measure, at an arbitrary
centre. This suffices for density after interchanging quantifiers. -/
@[expose] public section
namespace QINilpotent.PaperII.Generic
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Orbit MeasureTheory Measure NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {A B X : E →L[ℝ] E} {a : E ≃ₗ[ℝ] E}
    {U T : Submodule ℝ E}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem at_centre (h : ClosedGroup J) (p : A ∈ MatrixGroup.principal J)
    {f : (E →L[ℝ] E) → Y} (b : AnalyticOnNhd ℝ f univ)
    (u : ∃ B ∈ MatrixGroup.principal J, f B ≠ 0) :
    ∃ X : alg J, f (A * exp X.val) ≠ 0 := by
  obtain ⟨B,r,n⟩ := u
  obtain ⟨a,_,rfl⟩ := principal_sub J p
  by_contra! z
  have sm : AnalyticOnNhd ℝ (fun Z => f (operator a * Z)) univ :=
    fun x _ => (b _ (mem_univ _)).comp (f := fun Z => operator a * Z)
      (analyticAt_const.mul analyticAt_id)
  have e := propagate h (principal_mul (principal_inv p) r) sm (fun X t => z ⟨X,t⟩)
  exact n (by simpa only [← mul_assoc,op_inv,one_mul] using e)

variable {G : Type*} [MeasurableSpace G] {μ : Measure G} [SFinite μ]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

theorem density (h : ClosedGroup J) {f : G → (E →L[ℝ] E) → Y}
    (m : MeasurableSet {p : G × (E →L[ℝ] E) | f p.1 p.2 ≠ 0})
    (b : ∀ x, AnalyticOnNhd ℝ (f x) univ)
    (u : ∀ᵐ x ∂μ, ∃ B ∈ MatrixGroup.principal J, f x B ≠ 0) :
    MatrixGroup.principal J ⊆ closure {B | B ∈ MatrixGroup.principal J ∧ ∀ᵐ x ∂μ, f x B ≠ 0} := by
  intro A p
  let : MeasurableSpace (alg J) := borel (alg J)
  have : BorelSpace (alg J) := ⟨rfl⟩
  let ν : Measure (alg J) := addHaar
  let g (X : alg J) := A * exp X.val
  have lin (X : alg J) : AnalyticAt ℝ (fun Z : alg J => Z.val) X := by
    exact ContinuousLinearMap.analyticAt (𝕜 := ℝ) (alg J).subtypeL X
  have c : AnalyticOnNhd ℝ g univ := fun X _ => analyticAt_const.mul
    ((exp_analytic _).comp (lin X))
  have a : ∀ᵐ x ∂μ, ∀ᵐ X ∂ν, f x (g X) ≠ 0 := by
    filter_upwards [u] with x nx
    obtain ⟨X,w⟩ := at_centre h p (b x) nx
    apply ChartPolynomial.nonzero (f := f x ∘ g) ν _ w
    exact fun Z hz => (b x _ (mem_univ _)).comp (c Z hz)
  have t := continuousOn_univ.mp c.continuousOn
  have s := (ae_ae_comm (p := fun x X => f x (g X) ≠ 0)
    (m.preimage (measurable_fst.prodMk (t.measurable.comp measurable_snd)))).mp a
  refine closure_mono (s := g '' {X | ∀ᵐ x ∂μ, f x (g X) ≠ 0}) ?_ ?_
  · rintro _ ⟨X,k,rfl⟩
    exact ⟨principal_mul p (h.exp_principal X.property),k⟩
  · exact image_closure_subset_closure_image t ⟨0,dense_of_ae s 0,by simp [g]⟩

end QINilpotent.PaperII.Generic
