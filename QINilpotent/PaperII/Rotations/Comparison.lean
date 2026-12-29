module

public import QINilpotent.PaperII.Rotations.Parameters

/-! Identify the two versions of the long bracket, then
identify the rotation operator on elementary planes with
the neutral action on short root vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (d : Pair G D α)

theorem Pair.cross_apply (X Y : rootSpace G T (-α)) :
    (d.system.cross X Y).val = cross X.val Y.val := by
  let W : rootSpace G T (-(α+α)) := ⟨_,d.long_mem X.property Y.property⟩
  have e (Z : rootSpace G T (-(α+α))) :
      d.system.long.dot Z (d.system.cross X Y) = d.system.long.dot Z W := by
    rw [d.system.dot_cross,d.short_dot,d.J_apply,d.system.long.symm,d.long_dot]
    exact (pair_cross α X.val Y.val Z.val).symm
  have t : d.system.cross X Y = W := by
    rw [← d.system.long.total (d.system.cross X Y)]
    simp only [e,d.system.long.total]
  exact congrArg Subtype.val t

theorem Pair.mult_D (X Y W : rootSpace G T (-α)) :
    br (rotation α X.val Y.val) W.val =
      (-2 : ℝ) • (d.system.D (d.system.short.plane X Y) W).val := by
  rw [d.rotation_action X.property Y.property W.property,d.system.plane_formula,
    d.system.short.plane_apply,cross_swap X.val W.val]
  simp only [Submodule.coe_sub,Submodule.coe_smul_of_tower,d.short_dot,
    d.J_apply,d.cross_apply,map_neg,LinearMap.neg_apply]
  module

end QINilpotent.PaperII.DoubleWall
