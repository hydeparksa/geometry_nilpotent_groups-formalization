module

public import QINilpotent.PaperII.Retract.Map

/-! The natural inclusion of a leaf is a graded Lie homomorphism.
A lift whose horizontal image lies in the leaf corestricts there. -/
@[expose] public section
namespace QINilpotent.PaperII.Retract
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}

variable (H : Stratified e D i c) (E : Submodule ℝ V)

noncomputable abbrev inclusion (e : ExpChart G L) (i : V →ₗ[ℝ] L) (E : Submodule ℝ V) :=
  (leafSpace e i E).subtypeL

omit [FiniteDimensional ℝ V] in
theorem included : GradedMap (H.leafChart E) (H.leaf_invariant E).restrict e D (inclusion e i E) where
  lie := (H.matches_leaf E).restrict_ad H.smooth
  scale := by
    intro r hr x
    apply e.exp.injective
    rw [D.linear_exp e hr]
    change D.δ r (e.exp x.val) =
      ((H.leafChart E).exp ((H.leaf_invariant E).restrict.linear (H.leafChart E) r x)).val
    rw [Dilations.linear_exp _ _ hr,invariant.restrict_apply _ hr]
    rfl

omit [FiniteDimensional ℝ V] in
theorem corestrict (u : Lift e i P A.toLinearMap) (h : ∀ x, P x ∈ E) :
    ∃ R : L →L[ℝ] leafSpace e i E,
      GradedMap e D (H.leafChart E) (H.leaf_invariant E).restrict R ∧
        ∀ x, (R x).val = A x := by
  let R := A.codRestrict (leafSpace e i E) (lands H u h)
  refine ⟨R,⟨?_,?_⟩,fun _ => rfl⟩
  · intro x y
    apply Subtype.ext
    rw [show ((H.leafChart E).ad (R x) (R y)).val = e.ad (A x) (A y)
      from (included H E).lie _ _]
    exact u.bracket H x y
  · intro r hr x
    apply Subtype.ext
    exact ((included H E).scale hr (R x)).symm.trans (scale H u hr x)

def Split : Prop := ∃ R : L →L[ℝ] leafSpace e i E,
  GradedMap e D (H.leafChart E) (H.leaf_invariant E).restrict R ∧
    ∀ x : leafSpace e i E, R x.val = x

theorem split_of_projection (m : P ∈ closure (operators (fullGroup H.horizontal)))
    (h : ∀ x, P x ∈ E) (f : ∀ x ∈ E, P x = x) : Split H E := by
  have u := extend_lift H m
  obtain ⟨R,r,k⟩ := corestrict H E u h
  exact ⟨R,r,fun x => Subtype.ext ((k _).trans (fixes u f x.property))⟩

end QINilpotent.PaperII.Retract
