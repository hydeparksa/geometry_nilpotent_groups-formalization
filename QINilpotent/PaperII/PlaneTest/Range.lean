module

public import QINilpotent.PaperII.PlaneOrbit.Generic

/-! The orthogonal projection onto the image is Borel, with no restriction on rank. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}

noncomputable def projector (L : E →L[ℝ] V) := L.toLinearMap.range.starProjection

omit [FiniteDimensional ℝ V] in
theorem sufficient (B : V →L[ℝ] E)
    (p : ∀ x y, ⟪L x,y - L (B y)⟫ = 0) : projector L = L.comp B := by
  ext y
  refine Submodule.eq_starProjection_of_mem_orthogonal (K := L.toLinearMap.range) ⟨B y,rfl⟩ ?_
  rintro _ ⟨x,rfl⟩
  exact p x y

omit [FiniteDimensional ℝ V] in
theorem factor (L : E →L[ℝ] V) : ∃ B : V →L[ℝ] E, projector L = L.comp B := by
  let R := L.toLinearMap.range
  obtain ⟨s,t⟩ := L.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    L.toLinearMap.range_rangeRestrict
  refine ⟨s.toContinuousLinearMap.comp R.orthogonalProjectionOnto,?_⟩
  ext y
  exact (congrArg Subtype.val (LinearMap.congr_fun t (R.orthogonalProjectionOnto y))).symm

omit [FiniteDimensional ℝ V] in
theorem preimage (K : Set (V →L[ℝ] V)) :
    projector ⁻¹' K =
      Prod.fst '' {z : (E →L[ℝ] V) × (V →L[ℝ] E) |
        z.1.comp z.2 ∈ K ∧ ∀ x y, ⟪z.1 x,y - z.1 (z.2 y)⟫ = 0} := by
  ext L
  constructor
  · intro l
    obtain ⟨B,t⟩ := factor L
    refine ⟨(L,B),⟨t ▸ (show projector L ∈ K from l),fun x y => ?_⟩,rfl⟩
    change ⟪L x,y - L.comp B y⟫ = 0
    rw [← t]
    exact (L.toLinearMap.range.sub_starProjection_mem_orthogonal y) _ ⟨x,rfl⟩
  rintro ⟨⟨L,B⟩,⟨m,p⟩,rfl⟩
  change projector L ∈ K
  rw [sufficient (L := L) B p]
  exact m

theorem measurable_projector [MeasurableSpace (E →L[ℝ] V)] [BorelSpace (E →L[ℝ] V)]
    [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)] :
    Measurable (projector (E := E) (V := V)) := by
  apply measurable_of_isClosed
  intro K k
  rw [preimage]
  have c : IsClosed {z : (E →L[ℝ] V) × (V →L[ℝ] E) |
      z.1.comp z.2 ∈ K ∧ ∀ x y, ⟪z.1 x,y - z.1 (z.2 y)⟫ = 0} := by
    have h : Continuous (fun z : (E →L[ℝ] V) × (V →L[ℝ] E) => z.1.comp z.2) :=
      continuous_fst.clm_comp continuous_snd
    have m : IsClosed {z : (E →L[ℝ] V) × (V →L[ℝ] E) |
        ∀ x y, ⟪z.1 x,y - z.1 (z.2 y)⟫ = 0} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
        ((continuous_fst.clm_apply continuous_const).inner (𝕜 := ℝ)
          (continuous_const.sub (continuous_fst.clm_apply (continuous_snd.clm_apply continuous_const))))
        continuous_const
    exact (k.preimage h).inter m
  obtain ⟨C,t,e⟩ :=
    (isSigmaCompact_univ.of_isClosed_subset c (subset_univ _)).image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion fun n => (t n).measurableSet

end QINilpotent.PaperII.PlaneTest
