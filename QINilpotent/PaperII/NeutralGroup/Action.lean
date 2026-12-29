module

public import QINilpotent.PaperII.NeutralGroup.Group

/-! The parameter actions of the torus normaliser. The
restriction to the connected neutral group fixes every root. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations
open WallLine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

noncomputable def rootAction (c : ClosedGroup G) (a : Normalises G T A)
    (e : a.twist β = β) : Module.End ℝ (rootSpace G T (-β)) :=
  (rot A).restrict fun _ x => by
    have t : a.twist (-β) = -β := congrArg Neg.neg e
    exact t ▸ a.root c x

theorem rootAction_apply (c : ClosedGroup G) (a : Normalises G T A)
    (e : a.twist β = β) (X : rootSpace G T (-β)) :
    (rootAction c a e X).val = rot A X.val := rfl

theorem rootAction_orthogonal (c : ClosedGroup G) (a : Normalises G T A)
    (e : a.twist β = β) (n : β ≠ 0) :
    (parameterFrame G n).Orthogonal (rootAction c a e) := by
  intro X Y
  rw [parameter_dot,parameter_dot,rootAction_apply,rootAction_apply,dot_apply,dot_apply,
    rot_isometry a.orthogonal]

noncomputable def action (c : ClosedGroup G) (h : A ∈ connected G T) (β : T →ₗ[ℝ] ℝ) :
    Module.End ℝ (rootSpace G T (-β)) :=
  rootAction c _ ((connected_mem h).2.trivial (connected_mem h).1 β)

theorem action_apply (c : ClosedGroup G) (h : A ∈ connected G T) (β : T →ₗ[ℝ] ℝ)
    (X : rootSpace G T (-β)) : (action c h β X).val = rot A X.val := rfl

theorem action_orthogonal (c : ClosedGroup G) (h : A ∈ connected G T) (n : β ≠ 0) :
    (parameterFrame G n).Orthogonal (action c h β) := rootAction_orthogonal _ _ _ _

theorem action_inverse (c : ClosedGroup G) (h : A ∈ connected G T) (β : T →ₗ[ℝ] ℝ) :
    action c h β * action c (connected_adj h) β = 1 := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  rw [mul_apply_eq_comp,action_apply,action_apply,cancel_rot (connected_mem h).1,
    one_apply_eq_self]

theorem action_mul (c : ClosedGroup G) (h : A ∈ connected G T) (k : B ∈ connected G T)
    (β : T →ₗ[ℝ] ℝ) : action c (principal_mul h k) β = action c h β * action c k β := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  exact rot_mul A B X.val

end QINilpotent.PaperII.DoubleWall
