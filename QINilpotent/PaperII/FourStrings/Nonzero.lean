module

public import QINilpotent.PaperII.FourStrings.Bivector

/-! Contraction by the highest covector picks out the last of the four vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Higher
open Higher.ShortString SymbolTest

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}
variable {P Q : V →L[ℝ] V} {γ ξ η : T →ₗ[ℝ] ℝ} {J : Set (T →ₗ[ℝ] ℝ)}

namespace Four
variable (d : Four (fullGroup H.horizontal) Y μ x α β P Q)

noncomputable def test (H : Stratified e D i c) (x : V) : L →L[ℝ] ℝ :=
  ((innerₗ V x).comp H.first).toContinuousLinearMap

omit [FiniteDimensional ℝ V] in
theorem test_apply (H : Stratified e D i c) (x y : V) : test H x (i y) = ⟪x,y⟫ := by
  change ⟪x,H.first (i y)⟫ = _
  rw [H.first_incl]

omit [FiniteDimensional ℝ V] in
theorem point_ne (H : Stratified e D i c) (n : x ≠ 0) : point (i x) ≠ 0 := by
  intro r
  let f : Form L 1 := ContinuousAlternatingMap.ofSubsingleton ℝ L ℝ (0 : Fin 1) (test H x)
  have h : test H x (i x) = 0 := DFunLike.congr_fun r f
  rw [test_apply,inner_self_eq_zero] at h
  exact n h

theorem tensor_ne : d.tensor ≠ 0 := by
  intro r
  have t := congrArg (cap (test H x) 1) r
  rw [tensor,map_sub (cap (test H x) 1),pair_cap,pair_cap,map_zero] at t
  have u (v) : test H x (i (P v)) = 0 := by
    rw [test_apply,← ContinuousLinearMap.adjoint_inner_left,d.up₀,inner_zero_left]
  have z (v) : test H x (i (Q v)) = 0 := by
    rw [test_apply,← ContinuousLinearMap.adjoint_inner_left,d.lift₀,inner_zero_left]
  rw [u,u,z,test_apply,real_inner_self_eq_norm_sq,d.frame.unit,one_pow] at t
  exact point_ne H d.nonzero (by
    simp at t
    exact (sub_zero (point (i (P (Q (P x)))))).symm.trans t)

end Four

end QINilpotent.PaperII.Images
