module

public import QINilpotent.PaperII.DoubleWall.Relations

/-! Paper II §12, mult:D in its basis-free form. The extra
term in the sectional pairing is a non-negative multiple of the
squared norm of the long bracket. -/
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

omit [FiniteDimensional ℝ V] in
theorem cross_self (X : V →L[ℝ] V) : cross X X = 0 := by
  rw [cross_apply,br_eq,sub_self,smul_zero]

omit [FiniteDimensional ℝ V] in
theorem cross_swap (X Y : V →L[ℝ] V) : cross Y X = -cross X Y := by
  rw [cross_apply,cross_apply,br_skew Y,smul_neg]

theorem mixed_action (X Y Z : V →L[ℝ] V) :
    br (X†) (br Y Z) = (4 : ℝ) • cliff (cross Y Z) X := by
  rw [four_cross Y Z,map_smul,cliff_apply]

variable (d : Pair G D α)
include d

theorem Pair.rotation_action (u : X ∈ rootSpace G T (-α))
    (v : Y ∈ rootSpace G T (-α)) (w : Z ∈ rootSpace G T (-α)) :
    br (rotation α X Y) Z = (2 : ℝ) •
      (dot α Y Z • X - dot α X Z • Y +
        (cliff (cross Y Z) X + cliff (cross Z X) Y - cliff (cross X Y) Z)) := by
  have t := Strings.action d.toChamber d.ne u v w
  rw [mixed_action X,mixed_action Y,mixed_action Z] at t
  apply smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0)
  dsimp only
  rw [t,← smul_add,← smul_sub,smul_smul,show (2 : ℝ)*2 = 4 by norm_num,
    smul_add (4 : ℝ)]
  norm_cast

theorem Pair.sectional (u : X ∈ rootSpace G T (-α)) (v : UnitLowering G α Y) :
    dot α X (br (rotation α X Y) Y) =
      2 * (dot α X X - dot α X Y ^ 2) + 4 * dot (α+α) (cross X Y) (cross X Y) := by
  rw [d.rotation_action u v.1 v.1,v.2,one_smul,cross_self,cross_swap X Y,
    map_zero,LinearMap.zero_apply,map_neg,LinearMap.neg_apply,zero_add]
  have e := cliff_skew α (cross X Y) X Y
  rw [← pair_cross] at e
  simp only [map_smul,map_add,map_sub,map_neg,smul_eq_mul]
  rw [← neg_eq_iff_eq_neg.mpr e]
  ring

end QINilpotent.PaperII.DoubleWall
