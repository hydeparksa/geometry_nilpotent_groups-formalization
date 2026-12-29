module

public import QINilpotent.PaperII.Euler.Bracket

/-! A continuous choice of extensions to the algebra, valid on the
closure of the horizontal automorphism group. Evaluate bracket words
after substituting the given horizontal operator. -/
@[expose] public section
namespace QINilpotent.PaperII.Retract
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}

theorem lifts (m : Realises H a A) : Lift e i (operator a) A.toLinearMap := by
  have f (v) : A (i v) = i (operator a v) := by
    obtain ⟨U,hu,k⟩ := m
    exact e.exp.injective ((k _).trans (hu.2 v))
  exact ⟨f,fun v y => (bracket m (i v) y).trans (by rw [f]; rfl)⟩

theorem extension_exists (H : Stratified e D i c) :
    ∃ f : (V →L[ℝ] V) → (L →L[ℝ] L), Continuous f ∧
      ∀ ⦃a A⦄, Realises H a A → f (operator a) = A := by
  obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
  obtain ⟨r,hr⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (h.surjective H))
  refine ⟨fun P => q.toContinuousLinearMap.comp ((σ.act P).comp r.toContinuousLinearMap),
    continuous_const.clm_comp (σ.cont.clm_comp continuous_const),?_⟩
  intro a A m
  apply ContinuousLinearMap.ext
  intro x
  change q (σ.act (operator a) (r x)) = A x
  rw [← words_natural h m,← LinearMap.comp_apply,hr,LinearMap.id_apply]

noncomputable def extend (H : Stratified e D i c) :=
  Classical.choose (extension_exists H)

theorem extend_cont (H : Stratified e D i c) : Continuous (extend H) :=
  (extension_exists H).choose_spec.1

theorem extend_eq (m : Realises H a A) : extend H (operator a) = A :=
  (extension_exists H).choose_spec.2 m

theorem extend_realises (H : Stratified e D i c) (ma : a ∈ fullGroup H.horizontal) :
    Realises H a (extend H (operator a)) := by
  obtain ⟨A,m⟩ := realisation ma
  rwa [extend_eq m]

theorem extend_lift (H : Stratified e D i c)
    (m : P ∈ closure (operators (fullGroup H.horizontal))) :
    Lift e i P (extend H P).toLinearMap := by
  have d : ∀ Q ∈ operators (fullGroup H.horizontal), Lift e i Q (extend H Q).toLinearMap := by
    rintro _ ⟨a,ma,rfl⟩
    exact lifts (extend_realises H ma)
  have hc := extend_cont H
  have ci := i.toContinuousLinearMap.continuous
  constructor
  · intro v
    exact Set.EqOn.closure (s := operators (fullGroup H.horizontal)) (fun Q h => (d Q h).first v)
      (hc.clm_apply continuous_const) (ci.comp (continuous_id.clm_apply continuous_const)) m
  · intro v y
    exact Set.EqOn.closure (s := operators (fullGroup H.horizontal)) (fun Q h => (d Q h).generator v y)
      (hc.clm_apply continuous_const)
      ((e.ad.continuous.comp (ci.comp (continuous_id.clm_apply continuous_const))).clm_apply
        (hc.clm_apply continuous_const)) m

end QINilpotent.PaperII.Retract
