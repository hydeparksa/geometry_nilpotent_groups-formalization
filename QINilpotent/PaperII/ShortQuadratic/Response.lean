module

public import QINilpotent.PaperII.ShortFixed.Theorem
public import QINilpotent.PaperII.WallClass.Square

/-! After raising a square of a simple lowering, its value on the highest line is once again a simple lowering. The formula uses only the unit highest line. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne WallVolume WallSpectrum

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Quadratic


noncomputable def response (μ α : T →ₗ[ℝ] ℝ) (Y : V →L[ℝ] V) :
    Module.End ℝ (V →L[ℝ] V) :=
  let t : Module.End ℝ (V →L[ℝ] V) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearEquiv.toLinearMap
  (br.flip Y).comp ((br.flip Y).comp t -
    ((dot α).flip Y).smulRight (coroot α).val) +
    (2 * μ (coroot α) - 2) • ((dot α).flip Y).smulRight Y

theorem response_apply (μ α : T →ₗ[ℝ] ℝ) (X Y : V →L[ℝ] V) :
    response μ α Y X =
      br (Strings.rotation α X Y) Y + ((2 * μ (coroot α) - 2) * dot α X Y) • Y := by
  rw [mul_smul]
  rfl

theorem response_mem (c : Chamber M D) (a : α ≠ 0)
    (u : X ∈ rootSpace M T (-α)) (v : Y ∈ rootSpace M T (-α)) :
    response μ α Y X ∈ rootSpace M T (-α) := by
  have t := root_bracket c.closed (Strings.neutral c a u v).1 v
  rw [zero_add] at t
  rw [response_apply]
  exact Submodule.add_mem _ t (Submodule.smul_mem _ _ v)

variable (p : Summit M D μ x) (h : α ∈ positive M D)
include p h

theorem kills_rotation (u : X ∈ rootSpace M T (-α)) (v : Y ∈ rootSpace M T (-α)) : Strings.rotation α X Y x = 0 :=
  WallLine.neutral_line (Strings.neutral p.toChamber (ne_of_positive h) u v).1
    (skew_adj p.toChamber (ne_of_positive h) u v) p.line p.top

theorem raise_lower (u : X ∈ rootSpace M T (-α)) (v : Y ∈ rootSpace M T (-α)) :
    (X†) (Y x) = dot α X Y • (μ (coroot α) • x) := by
  have t := kills_rotation p h u v
  have z := Wall.raise_zero p.toChamber p.highest h.1 u p.top
  change (X†) (Y x) - Y ((X†) x) - dot α X Y • (coroot α).val x = 0 at t
  rwa [z,map_zero,sub_zero,mem_hSpace.mp p.top,sub_eq_zero] at t

theorem raise_square (u : X ∈ rootSpace M T (-α)) (v : Y ∈ rootSpace M T (-α)) :
    (X†) (Y (Y x)) = response μ α Y X x := by
  have a : (coroot α).val (Y x) = (μ (coroot α) - 2) • Y x := by
    rw [mem_hSpace.mp (root_shift v p.top),LinearMap.add_apply,LinearMap.neg_apply,
      coroot_value (ne_of_positive h),sub_eq_add_neg]
  have z := kills_rotation p h u v
  have t : br (Strings.rotation α X Y) Y x =
      (X†) (Y (Y x)) - Y ((X†) (Y x)) - dot α X Y • (coroot α).val (Y x) -
        Y (Strings.rotation α X Y x) := rfl
  rw [response_apply,add_apply,smul_apply,t,z,map_zero,sub_zero,a,raise_lower p h u v,map_smul,map_smul]
  module


end Quadratic

end QINilpotent.PaperII.Short
