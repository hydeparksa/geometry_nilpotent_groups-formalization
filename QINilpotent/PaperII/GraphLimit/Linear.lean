module

public import QINilpotent.PaperII.GenericFrame.Conclusion

/-! A prescribed graph is a linear identity on the derivative. Its
scalar components are precisely degree-one vanishing tests. -/
@[expose] public section
namespace QINilpotent.PaperII.GraphLimit
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open GenericFrame OrbitForms WeakMinor FormSpan
open MatrixGroup Variation Adapted Orbit
open MeasureTheory.Measure (IsHaarMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {A B : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L M : E →L[ℝ] V} {R S : Submodule ℝ V}
variable {D F : R →L[ℝ] S} {X : Submodule ℝ (R →L[ℝ] S)}
    [MeasurableSpace E] {μ : Measure E}
    {f : E → V} {k : ℝ≥0} {d : ℕ} {u : Basis (Fin (d+1)) ℝ R}
variable {g : E → V} {N : E →L[ℝ] V}

noncomputable def residual (D : R →L[ℝ] S) (A : V →L[ℝ] V) : V →L[ℝ] S :=
  S.orthogonalProjectionOnto.comp A - D.comp (R.orthogonalProjectionOnto.comp A)

noncomputable def test (D : R →L[ℝ] S) (A : V →L[ℝ] V) (ξ : S →L[ℝ] ℝ) : Form V 1 :=
  Relation.cov (ξ.comp (residual D A))

omit [FiniteDimensional ℝ E] in
theorem test_zero (h : ∀ᵐ z ∂μ, Lies D A (fderiv ℝ f z)) (ξ : S →L[ℝ] ℝ) :
    test D A ξ ∈ WeakMinor.null μ f 1 := by
  apply mem_null.mpr
  filter_upwards [h] with z e w
  change ξ (axis S A (fderiv ℝ f z) (w 0) - D (axis R A (fderiv ℝ f z) (w 0))) = 0
  rw [e,sub_self,map_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem lies_of_test (h : ∀ ξ : S →L[ℝ] ℝ, ∀ w : Fin 1 → E, test D A ξ (L ∘ w) = 0) :
    Lies D A L := by
  intro z
  apply form_sep
  intro ξ
  have t := h ξ (fun _ => z)
  change ξ (axis S A L z - D (axis R A L z)) = 0 at t
  rwa [map_sub,sub_eq_zero] at t

omit [FiniteDimensional ℝ E] in
theorem transfer (m : WeakMinor.null μ f 1 ≤ WeakMinor.null μ g 1)
    (h : ∀ᵐ z ∂μ, Lies D A (fderiv ℝ f z)) :
    ∀ᵐ z ∂μ, Lies D A (fderiv ℝ g z) := by
  let b := finBasis ℝ S
  have s (i) := mem_null.mp (m (test_zero h (Leaf.dual b i)))
  filter_upwards [ae_all_iff.mpr s] with z t
  intro v
  apply b.repr.injective
  ext i
  have a := t i (fun _ => v)
  change Leaf.dual b i (axis S A (fderiv ℝ g z) v - D (axis R A (fderiv ℝ g z) v)) = 0 at a
  rw [map_sub,sub_eq_zero] at a
  exact a

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem drop (a : Lies D A L) (b : Lies F A L) (n : D ≠ F) :
    finrank ℝ (axis R A L).toLinearMap.range < finrank ℝ R := by
  apply Submodule.finrank_lt
  intro w
  apply n
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := LinearMap.range_eq_top.mp w x
  exact (a z).symm.trans (b z)

end QINilpotent.PaperII.GraphLimit
