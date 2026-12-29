module

public import QINilpotent.PaperII.GraphLimit.Cyclic

/-! The complex rank-one obstruction. Fix the outside projection K
and vary the input frame. By closedness one may take the frame
K⁻¹R, where the projected graph is zero. -/
@[expose] public section
namespace QINilpotent.PaperII.GraphLimit
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open GenericFrame OrbitForms WeakMinor FormSpan
open MatrixGroup Variation Adapted Orbit
open MeasureTheory.Measure (IsHaarMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {A B C : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
    {R S U : Submodule ℝ V} {D : R →L[ℝ] S} {X : Submodule ℝ (R →L[ℝ] S)}
variable {v : R} {x y : V} {l r : V →ₗ[ℝ] ℝ}

theorem detect (p : Graph.Simple J ⊤) (z : R ≤ Sᗮ) (s : S ≠ ⊥) (v : R) (n : v ≠ 0)
    (h : ∀ A ∈ MatrixGroup.principal J, ∀ᶠ B in generic J,
      Transverse R A (B.comp R.subtypeL) ∧ residual (name R S A (B.comp R.subtypeL)) A x = 0) :
    x = 0 := by
  by_contra e
  apply s
  apply (Submodule.orthogonal_eq_top_iff S).mp
  apply span p e
  intro A a
  obtain ⟨g,_,rfl⟩ := principal_sub J a
  let L : R →L[ℝ] V := (innerSL ℝ v).smulRight x
  have t : ∀ᶠ B in generic J, Compatible (joint R S) (operator g) (B.comp R.subtypeL) L := by
    filter_upwards [h _ a] with B b
    apply (implies b.1 (b.1.lies S)).mpr
    intro w
    apply sub_eq_zero.mp
    change residual (name R S (operator g) (B.comp R.subtypeL)) (operator g)
      (⟪v,w⟫ • x) = 0
    rw [map_smul,b.2,smul_zero]
  have c : IsClosed {B : V →L[ℝ] V | Compatible (joint R S) (operator g) (B.comp R.subtypeL) L} :=
    GenericFrame.closed _ continuous_const (continuous_id.clm_comp continuous_const) continuous_const
  have y := closure_minimal (Subset.rfl) c (GenericFrame.dense t (principal_inv a))
  have u : Lies (0 : R →L[ℝ] S) (operator g) ((operator g⁻¹).comp R.subtypeL) := by
    intro w
    change S.orthogonalProjectionOnto ((operator g * operator g⁻¹) w.val) = 0
    rw [op_inv]
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (z w.property)
  have w := (implies (transverse_inverse g R) u).mp y v
  change S.orthogonalProjectionOnto (operator g (⟪v,v⟫ • x)) = 0 at w
  rw [map_smul,map_smul] at w
  exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
    ((smul_eq_zero.mp w).resolve_left (inner_self_ne_zero.mpr n))

theorem no_rank (p : Graph.Simple J ⊤) (j : ClosedGroup J)
    (z : R ≤ Sᗮ) (s : S ≠ ⊥) (v : R) (n : v ≠ 0) :
    Moments.NoRankOne (constraints J R S).subtype := by
  intro l r x y U T h f
  by_cases a : l = 0 ∧ r = 0
  · exact Or.inl a
  have b (A) (m : A ∈ MatrixGroup.principal J) :
      ∀ᶠ B in generic J, Transverse R A (B.comp R.subtypeL) ∧
        residual (name R S A (B.comp R.subtypeL)) A x = 0 ∧
        residual (name R S A (B.comp R.subtypeL)) A y = 0 := by
    have vn : v.val ≠ 0 := fun t => n (Subtype.ext t)
    filter_upwards [mem j,transverse_generic j m R,separate p j vn a] with B k q t
    have c := U.property A m B k q v
    have d := T.property A m B k q v
    change ∀ w, U.val w = _ at h
    change ∀ w, T.val w = _ at f
    rw [h,map_sub,map_smul,map_smul] at c
    rw [f,map_add,map_smul,map_smul] at d
    exact ⟨q,Separation.complex_zero t c d⟩
  exact Or.inr ⟨detect p z s v n fun _ m => (b _ m).mono fun _ e => ⟨e.1,e.2.1⟩,
    detect p z s v n fun _ m => (b _ m).mono fun _ e => ⟨e.1,e.2.2⟩⟩

end QINilpotent.PaperII.GraphLimit
