module

public import QINilpotent.PaperII.GenericFrame.Filter

/-! An injective projection at one group element remains injective
generically. Compose with a fixed left inverse to obtain one analytic
scalar test. -/
@[expose] public section
namespace QINilpotent.PaperII.GenericFrame
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open LocalWeights OrbitForms
open MatrixGroup Variation Adapted Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {A B : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L M : E →L[ℝ] V} {P : V →L[ℝ] W} {R S : Submodule ℝ V}

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] in
theorem determinant (L : E →L[ℝ] V) (P : V →L[ℝ] W) (C : W →L[ℝ] E) :
    AnalyticOnNhd ℝ (fun A : V →L[ℝ] V =>
      (C.comp (P.comp (A.comp L))).det) univ := by
  let e := finBasis ℝ E
  let f : (V →L[ℝ] V) →L[ℝ] Fin (finrank ℝ E) → E :=
    ContinuousLinearMap.pi fun i => C.comp (P.comp (ContinuousLinearMap.apply ℝ V (L (e i))))
  have q : (fun A : V →L[ℝ] V => (C.comp (P.comp (A.comp L))).det) =
      (volumeForm e).toContinuousMultilinearMap ∘ f := by
    funext A
    let B := (C.comp (P.comp (A.comp L))).toLinearMap
    change B.det = e.det (B ∘ e)
    rw [e.det_comp,e.det_self,mul_one]
  rw [q]
  exact fun A _ => (volumeForm e).toContinuousMultilinearMap.analyticAt.comp (f.analyticAt A)

theorem injective (j : ClosedGroup J) (a : A ∈ MatrixGroup.principal J)
    (t : Function.Injective (P.comp (A.comp L))) :
    ∀ᶠ B in generic J, Function.Injective (P.comp (B.comp L)) := by
  obtain ⟨C,c⟩ := (P.comp (A.comp L)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr t)
  have w : (C.toContinuousLinearMap.comp (P.comp (A.comp L))).det ≠ 0 := by
    change LinearMap.det (C ∘ₗ _) ≠ 0
    rw [c,LinearMap.det_id]
    exact one_ne_zero
  filter_upwards [nonzero j (determinant L P C.toContinuousLinearMap) a w] with B b
  intro x y e
  exact (LinearMap.equivOfDetNeZero _ b).injective (congrArg C e)

theorem visible (j : ClosedGroup J) (t : Visible J R L) :
    ∀ᶠ A in generic J, Function.Injective (R.orthogonalProjectionOnto.comp (A.comp L)) := by
  obtain ⟨A,a,h⟩ := t
  exact injective j a h

end QINilpotent.PaperII.GenericFrame
