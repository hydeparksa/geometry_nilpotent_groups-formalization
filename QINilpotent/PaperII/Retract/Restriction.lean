module

public import QINilpotent.PaperII.Retract.Invariant

/-! Restrict an automorphism that preserves a horizontal subspace.
The induced map on the leaf is determined by the inclusion. -/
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
    {R : leafSpace e i E →L[ℝ] leafSpace e i E} {M : Subgroup (V ≃ₗ[ℝ] V)}

def Restricts (A : L →L[ℝ] L) (R : leafSpace e i E →L[ℝ] leafSpace e i E) :=
  ∀ x : leafSpace e i E, (R x).val = A x.val

theorem restriction (m : Realises H a A) (s : operator a ∈ preserving E) :
    ∃ R : leafSpace e i E →L[ℝ] leafSpace e i E, Restricts A R :=
  ⟨(A.comp (inclusion e i E)).codRestrict _ (fun x =>
    preserves_leaf H (lifts m) s x.property), fun _ => rfl⟩

omit [FiniteDimensional ℝ V]

theorem Restricts.graded_map (r : Restricts A R) (u : Lift e i P A.toLinearMap)
    (H : Stratified e D i c) :
    GradedMap (H.leafChart E) (H.leaf_invariant E).restrict
      (H.leafChart E) (H.leaf_invariant E).restrict R := by
  have b (x y : leafSpace e i E) : ((H.leafChart E).ad x y).val = e.ad x.val y.val :=
    (included H E).lie x y
  have s (x : leafSpace e i E) {t : ℝ} (ht : 0 < t) :
      ((H.leaf_invariant E).restrict.linear (H.leafChart E) t x).val = D.linear e t x.val :=
    ((included H E).scale ht x).symm
  constructor
  · intro x y
    apply Subtype.ext
    rw [r,b,b,r,r]
    exact u.bracket H x.val y.val
  · intro t ht x
    apply Subtype.ext
    rw [s _ ht,r,r,s _ ht]
    exact scale H u ht x.val

omit [FiniteDimensional ℝ L] in
theorem Restricts.push (r : Restricts A R) (x : Chain (leafSpace e i E) n) :
    pushChain A n (includeChain e i E n x) = includeChain e i E n (pushChain R n x) := by
  apply ContinuousLinearMap.ext
  intro α
  rw [Homology.push_apply,includeChain,along_apply,along_apply,Homology.push_apply]
  congr 1
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg α (funext fun l => (r (v l)).symm)

end QINilpotent.PaperII.Retract
