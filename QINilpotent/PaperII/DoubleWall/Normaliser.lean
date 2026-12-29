module

public import QINilpotent.PaperII.DoubleWall.Rotation

/-! Paper II §12. Infinitesimal equivariance of the Clifford
action. For the rotations coming from short lowerings we can
also read off the action on the long roots by Jacobi. -/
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

theorem equivariant (s : A† = -A) (Z X : V →L[ℝ] V) :
    br A (cliff Z X) = cliff (br A Z) X + cliff Z (br A X) := by
  simp only [cliff_apply,br_jacobi A (X†),br_adj,s,map_neg,br_skew (X†) A,neg_neg]
  exact add_comm _ _

variable (d : Pair G D α)
include d

theorem Pair.rotate_long (v : Y ∈ rootSpace G T (-α))
    (z : Z ∈ rootSpace G T (-(α+α))) (X : V →L[ℝ] V) :
    br (rotation α X Y) Z = (4 : ℝ) • (dot α X Y • Z - cross Y (cliff Z X)) := by
  have t := br_jacobi (X†) Y Z
  rw [br_skew Y Z,d.no_triple z v,neg_zero,map_zero,eq_comm,add_eq_zero_iff_eq_neg] at t
  rw [Strings.rotation,map_sub br,LinearMap.sub_apply,t,map_smul br,LinearMap.smul_apply,
    z.2,LinearMap.neg_apply,LinearMap.add_apply,coroot_value d.ne,
    show (2 : ℝ) + 2 = 4 by norm_num,neg_smul,smul_neg,smul_comm (dot α X Y),
    four_cross Y (br (X†) Z),← cliff_apply,smul_sub]
  abel

theorem Pair.anticommute (a : A ∈ rootSpace G T (-(α+α)))
    (b : B ∈ rootSpace G T (-(α+α))) (h : dot (α+α) A B = 0)
    (u : X ∈ rootSpace G T (-α)) :
    cliff A (cliff B X) = -cliff B (cliff A X) := by
  have e := d.anticommutator b a u
  rw [h,mul_zero,neg_zero,zero_smul,add_eq_zero_iff_eq_neg] at e
  exact e

end QINilpotent.PaperII.DoubleWall
