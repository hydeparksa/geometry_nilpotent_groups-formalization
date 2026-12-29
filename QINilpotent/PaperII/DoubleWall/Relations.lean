module

public import QINilpotent.PaperII.DoubleWall.Clifford

/-! Polarisation of the square and skew identities. A fixed
unit short vector identifies the long parameter space isometrically
with a subspace orthogonal to that vector. -/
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

theorem perpendicular (α : T →ₗ[ℝ] ℝ) (Z X : V →L[ℝ] V) :
    dot α (cliff Z X) X = 0 := by
  have t := cliff_skew α Z X X
  rw [dot_symm α X] at t
  linarith

variable (d : Pair G D α)
include d

theorem Pair.anticommutator (z : Z ∈ rootSpace G T (-(α+α)))
    (y : Y ∈ rootSpace G T (-(α+α))) (u : X ∈ rootSpace G T (-α)) :
    cliff Y (cliff Z X) + cliff Z (cliff Y X) = -(2 * dot (α+α) Y Z) • X := by
  have e := d.square (Submodule.add_mem _ y z) u
  simp only [map_add,LinearMap.add_apply,d.square y u,d.square z u,dot_symm (α+α) Z Y,
    neg_smul,add_smul] at e
  rw [two_mul,neg_smul,add_smul]
  apply add_left_cancel (a := -(dot (α+α) Y Y • X) - dot (α+α) Z Z • X)
  convert e using 1 <;> abel

theorem Pair.dot_image (z : Z ∈ rootSpace G T (-(α+α)))
    (v : Y ∈ rootSpace G T (-α)) :
    dot α (cliff Z X) (cliff Z Y) = dot (α+α) Z Z * dot α X Y := by
  rw [cliff_skew,d.square z v,map_smul,smul_eq_mul,neg_mul,neg_neg]

theorem Pair.isometry (z : Z ∈ rootSpace G T (-(α+α))) (y : Y ∈ rootSpace G T (-(α+α)))
    (u : UnitLowering G α X) : dot α (cliff Y X) (cliff Z X) = dot (α+α) Y Z := by
  have t := congrArg (dot α X) (d.anticommutator z y u.1)
  rw [map_add,map_smul,smul_eq_mul,u.2,mul_one,← neg_eq_iff_eq_neg.mpr
    (cliff_skew α Y X (cliff Z X)),← neg_eq_iff_eq_neg.mpr
    (cliff_skew α Z X (cliff Y X)),dot_symm α (cliff Z X)] at t
  linarith

end QINilpotent.PaperII.DoubleWall
