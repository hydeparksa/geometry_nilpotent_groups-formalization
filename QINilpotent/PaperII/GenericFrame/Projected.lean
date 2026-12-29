module

public import QINilpotent.PaperII.GenericFrame.Pairs

/-! A family of frames in one orbit. At generic group elements the
graph labels read from these frames are precisely those of the
projected Lipschitz maps. -/
@[expose] public section
namespace QINilpotent.PaperII.GenericFrame
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open LocalWeights OrbitForms
open MatrixGroup Variation Adapted Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {A B : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L M : E →L[ℝ] V} {R S : Submodule ℝ V}
variable {D F : R →L[ℝ] S} {X : Submodule ℝ (R →L[ℝ] S)}
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {f : E → V} {k : ℝ≥0} {d : ℕ} {u : Basis (Fin (d+1)) ℝ R}

structure Family (μ : Measure E) (J : Subgroup (V ≃ₗ[ℝ] V)) (X : Submodule ℝ (R →L[ℝ] S))
    (f : E → V) : Prop where
  dim : finrank ℝ E = finrank ℝ R
  inj : ∀ᵐ z ∂μ, Function.Injective (fderiv ℝ f z)
  carries : ∀ᵐ z ∂μ, Carries J R (fderiv ℝ f z)
  graphs : ∀ᵐ z ∂μ, ∀ A ∈ MatrixGroup.principal J,
    Transverse R A (fderiv ℝ f z) → name R S A (fderiv ℝ f z) ∈ X

noncomputable def project (R : Submodule ℝ V) (A : V →L[ℝ] V) (f : E → V) :=
  (R.orthogonalProjectionOnto.comp A) ∘ f

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem lip (p : LipschitzWith k f) (A : V →L[ℝ] V) (R : Submodule ℝ V) :
    LipschitzWith (‖R.orthogonalProjectionOnto.comp A‖₊*k) (project R A f) :=
  (R.orthogonalProjectionOnto.comp A).lipschitzWith.comp p

omit [FiniteDimensional ℝ E] [IsAddHaarMeasure μ] [BorelSpace E] in
theorem Family.visible (h : Family μ J X f) (p : PolarGroup J) :
    ∀ᵐ z ∂μ, Visible J R (fderiv ℝ f z) := by
  filter_upwards [h.inj,h.carries] with z t u using u.visible p t

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem eq {z : E} (t : DifferentiableAt ℝ f z) (A : V →L[ℝ] V) (R : Submodule ℝ V) :
    fderiv ℝ (project R A f) z = axis R A (fderiv ℝ f z) :=
  ((R.orthogonalProjectionOnto.comp A).hasFDerivAt.comp z t.hasFDerivAt).fderiv

theorem label (p : LipschitzWith k f) (A : V →L[ℝ] V) (R S : Submodule ℝ V) :
    ∀ᵐ z ∂μ, GraphLabel.label (project R A f) (project S A f) z = name R S A (fderiv ℝ f z) := by
  filter_upwards [p.ae_differentiableAt] with z t
  rw [GraphLabel.label,eq t,eq t,name]

theorem Family.valid (h : Family μ J X f) (p : PolarGroup J) (j : ClosedGroup J)
    (b : LipschitzWith k f) :
    ∀ᶠ A in generic J, GraphLabel.Valid μ X (project R A f) (project S A f) := by
  filter_upwards [mem j,transverse_ae j (measurable_fderiv ℝ f) (h.visible p) h.dim] with A a t
  filter_upwards [h.graphs,b.ae_differentiableAt,t,label b A R S] with z q r s l
  rw [eq r,l]
  exact ⟨s,q A a s⟩

end QINilpotent.PaperII.GenericFrame
