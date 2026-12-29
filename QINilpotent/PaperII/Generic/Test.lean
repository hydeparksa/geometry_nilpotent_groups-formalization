module

public import QINilpotent.PaperII.Generic.Density
public import QINilpotent.PaperII.Orbit.Transverse
public import QINilpotent.Common.Polynomial.Determinant

/-! The projected determinant detects transversality. On each plane of
the orbit, a rotation back to the initial plane gives a nonzero test. -/
@[expose] public section
namespace QINilpotent.PaperII.Generic
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Orbit MeasureTheory Measure NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {A B X : E →L[ℝ] E} {a : E ≃ₗ[ℝ] E}
    {U T : Submodule ℝ E}

noncomputable def test (L : U →L[ℝ] E) (A : E →L[ℝ] E) :=
  (U.orthogonalProjectionOnto.comp (A.comp L)).det

theorem analytic (L : U →L[ℝ] E) : AnalyticOnNhd ℝ (test L) univ := by
  let R : (E →L[ℝ] E) →ₗ[ℝ] U →L[ℝ] U :=
    { toFun := fun A => U.orthogonalProjectionOnto.comp (A.comp L)
      map_add' := fun A B => by ext; simp
      map_smul' := fun c A => by ext; simp }
  exact (PolynomialMap.linear R).detCLM.analytic

theorem continuous_test (U : Submodule ℝ E) :
    Continuous (fun p : (U →L[ℝ] E) × (E →L[ℝ] E) => test p.1 p.2) :=
  ContinuousLinearMap.continuous_det.comp
    (continuous_const.clm_comp (continuous_snd.clm_comp continuous_fst))

variable {L : U →L[ℝ] E}

theorem passes : test L A ≠ 0 ↔
    Function.Injective (fun x : U => U.orthogonalProjectionOnto (A (L x))) := by
  change (U.orthogonalProjectionOnto.comp (A.comp L)).toLinearMap.det ≠ 0 ↔ _
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot]
  rfl

theorem trans (p : test L A ≠ 0) : Transverse U (push A (LinearMap.range L.toLinearMap)) := by
  have b := passes.mp p
  constructor
  · rintro ⟨_,_,⟨x,rfl⟩,rfl⟩ ⟨_,_,⟨y,rfl⟩,rfl⟩ e
    have d := b (a₁ := x) (a₂ := y) e
    subst y
    rfl
  · intro y
    obtain ⟨x,e⟩ := (LinearMap.injective_iff_surjective
      (f := (U.orthogonalProjectionOnto.comp (A.comp L)).toLinearMap)).mp b y
    exact ⟨⟨_,_,⟨x,rfl⟩,rfl⟩,e⟩

theorem some_test (p : LinearMap.range L.toLinearMap ∈ orbit J U) :
    ∃ B ∈ MatrixGroup.principal J, test L B ≠ 0 := by
  obtain ⟨A,k,r⟩ := p
  obtain ⟨a,_,rfl⟩ := principal_sub J k
  refine ⟨_,principal_inv k,passes.mpr ?_⟩
  apply (LinearMap.injective_iff_surjective
    (f := (U.orthogonalProjectionOnto.comp ((operator a⁻¹).comp L)).toLinearMap)).mpr
  intro y
  have m : a y ∈ LinearMap.range L.toLinearMap := r ▸ (show a y ∈ push (operator a) U from
    ⟨_,y.property,rfl⟩)
  obtain ⟨x,e⟩ := m
  refine ⟨x,?_⟩
  change U.orthogonalProjectionOnto (a.symm (L.toLinearMap x)) = y
  rw [e,a.symm_apply_apply]
  simp

theorem transverse_dense (h : ClosedGroup J)
    {G : Type*} [MeasurableSpace G] {μ : Measure G} [SFinite μ]
    [MeasurableSpace (U →L[ℝ] E)] [BorelSpace (U →L[ℝ] E)]
    {u : G → U →L[ℝ] E} (m : Measurable u)
    (b : ∀ᵐ x ∂μ, LinearMap.range (u x).toLinearMap ∈ orbit J U) :
    MatrixGroup.principal J ⊆ closure {B | B ∈ MatrixGroup.principal J ∧
      ∀ᵐ x ∂μ, Transverse U (push B (LinearMap.range (u x).toLinearMap))} := by
  let : MeasurableSpace (E →L[ℝ] E) := borel (E →L[ℝ] E)
  have : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  have t := (continuous_test U).measurable.comp
    ((m.comp (measurable_fst (β := (E →L[ℝ] E)))).prodMk measurable_snd)
  have q : MeasurableSet {p : G × (E →L[ℝ] E) | test (u p.1) p.2 ≠ 0} :=
    (measurableSet_eq_fun t measurable_const).compl
  refine (density h q (fun x => analytic (u x)) (b.mono fun _ k => some_test k)).trans
    (closure_mono ?_)
  exact fun _ e => ⟨e.1,e.2.mono fun _ => trans⟩

end QINilpotent.PaperII.Generic
