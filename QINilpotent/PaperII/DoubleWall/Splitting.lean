module

public import QINilpotent.PaperII.DoubleWall.Relations

/-! Paper II §12, mult:rotation. Fixing a unit short lowering
gives a linear splitting of the long bracket. The corresponding
dimension statement follows from the invariant splitting in Divisibility. -/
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

theorem Pair.splitting (u : UnitLowering G α X) (z : Z ∈ rootSpace G T (-(α+α))) :
    cross X (cliff Z X) = Z := by
  let W := cross X (cliff Z X) - Z
  have w : W ∈ rootSpace G T (-(α+α)) :=
    Submodule.sub_mem _ (d.long_mem u.1 (d.short_mem z u.1)) z
  apply sub_eq_zero.mp
  by_contra f
  have p := dot_pos (ne_of_positive d.long) f
  have e : dot (α+α) W W = 0 := by
    conv_lhs => arg 1; unfold W
    rw [map_sub (dot _),LinearMap.sub_apply,pair_cross,d.isometry z w u,dot_symm _ W,sub_self]
  exact p.ne' e

end QINilpotent.PaperII.DoubleWall
