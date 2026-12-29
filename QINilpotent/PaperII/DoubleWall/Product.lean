module

public import QINilpotent.PaperII.DoubleWall.Splitting
public import QINilpotent.PaperII.DoubleWall.Normaliser

/-! Paper II §12. The pointwise J² condition. Compute the action of
the same rotation on u and on Jₐu and use equivariance. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {d : Pair G D α}

variable (d : Pair G D α)
include d

theorem Pair.six (u : UnitLowering G α X) (b : B ∈ rootSpace G T (-(α+α))) :
    br (rotation α X (cliff B X)) X = (-6 : ℝ) • cliff B X := by
  rw [d.rotation_action u.1 (d.short_mem b u.1) u.1,perpendicular,u.2,cross_self,
    cross_swap X (cliff B X),d.splitting u b,map_neg,LinearMap.neg_apply,
    map_zero cliff,LinearMap.zero_apply]
  module

theorem Pair.product (u : UnitLowering G α X) (a : A ∈ rootSpace G T (-(α+α)))
    (b : B ∈ rootSpace G T (-(α+α))) (o : dot (α+α) A B = 0) :
    cliff A (cliff B X) = cliff (cross (cliff A X) (cliff B X)) X := by
  have v := d.short_mem b u.1
  have w := d.short_mem a u.1
  have t := equivariant (skew_adj d.toChamber d.ne u.1 v) A X
  have f : dot α X (cliff A X) = 0 := (dot_symm _ _ _).trans (perpendicular _ _ _)
  have g : dot α X (cliff B X) = 0 := (dot_symm _ _ _).trans (perpendicular _ _ _)
  rw [d.rotation_action u.1 v w,d.rotate_long v a,d.six u b,d.isometry a b u,
    dot_symm _ B A,o,f,g,cross_swap X (cliff A X),d.splitting u a,d.splitting u b,
    cross_swap (cliff A X) (cliff B X)] at t
  simp only [map_neg,LinearMap.neg_apply,zero_smul,zero_sub,neg_neg,map_smul,
    LinearMap.smul_apply,← neg_eq_iff_eq_neg.mpr (d.anticommute a b o u.1)] at t
  apply smul_right_injective _ (by norm_num : (6 : ℝ) ≠ 0)
  dsimp only
  linear_combination (norm := module) t

end QINilpotent.PaperII.DoubleWall
