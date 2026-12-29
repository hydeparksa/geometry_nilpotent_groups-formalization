module

public import QINilpotent.PaperII.WallVolume.Based

/-! Connected neutral elements fix the highest line pointwise. Even Carnot weight removes the sign elsewhere. -/
@[expose] public section
namespace QINilpotent.PaperII.WallVolume
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {C : Chain L n}

theorem connected_based (d : ActivePair M Y μ α) (b : X ∈ DoubleWall.connected M T) :
    Based M Y μ α X := by
  refine ⟨Member.connected d.closed b,fun x hx => ?_⟩
  by_cases n : x = 0
  · rw [n,map_zero]
  let f (A : V →L[ℝ] V) := ⟪A x,x⟫
  have cf : Continuous f := (ContinuousLinearMap.apply ℝ V x).continuous.inner continuous_const
  have pre : IsPreconnected (DoubleWall.connected M T) := isPreconnected_connectedComponentIn
  have hp : 0 < ⟪x,x⟫ := real_inner_self_pos.mpr n
  rcases (Member.connected (Y := Y) (α := α) d.closed b).top_sign d hx with e|e
  · exact e
  have h : 0 ∈ Icc (f X) (f 1) := by
    refine ⟨?_,hp.le⟩
    rw [show f X = ⟪X x,x⟫ from rfl,e,inner_neg_left]
    exact neg_nonpos.mpr hp.le
  obtain ⟨B,hB,eB⟩ := pre.intermediate_value b (principal_one _) cf.continuousOn h
  change ⟪B x,x⟫ = 0 at eB
  rcases (Member.connected (Y := Y) (α := α) d.closed hB).top_sign d hx with k|k
  · rw [k] at eB
    exact (hp.ne' eB).elim
  · rw [k,inner_neg_left,neg_eq_zero] at eB
    exact (hp.ne' eB).elim

theorem based_fixed (d : ActivePair (fullGroup H.horizontal) Y μ α) (cw : chainWeight e D j C)
    (even : Even j) (fix : ∀ X, Based (fullGroup H.horizontal) Y μ α X →
      pushChain (extend H X) _ C = C)
    (m : Member (fullGroup H.horizontal) Y α X) : pushChain (extend H X) _ C = C := by
  rcases m.normalise d with a|a
  · exact fix X a
  have h := fix (-X) a
  have neg := extend_eq (Face.negation H)
  change extend H (-1) = _ at neg
  rw [← mul_neg_one X,extend_mul H m.full (Member.minus_one H Y α).full,neg] at h
  change pushChain (extend H X) _ (pushChain (Face.signed H (-1)) _ C) = C at h
  rwa [Face.signed_action H _ cw,even.neg_one_pow,one_smul] at h

end QINilpotent.PaperII.WallVolume
