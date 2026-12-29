module

public import QINilpotent.PaperII.ShortQuadratic.Response

/-! The pairing of each response with the testing lowering is a sum of two squares. This avoids changing the orthonormal basis with the testing vector. -/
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


variable (d : Parameters M D α U)
include d

theorem rotation_square (u : X ∈ rootSpace M T (-α)) (v : Y ∈ rootSpace M T (-α)) :
    frob X (br (Strings.rotation α X Y) Y) =
      frob (Strings.rotation α X Y) (Strings.rotation α X Y) := by
  let A := Strings.rotation α X Y
  have h := Strings.neutral d.toChamber d.ne u v
  have e : frob X (br A Y) = frob A (br (X†) Y) := by
    rw [frob_symm X,frob_br,(d.closed.skew_iff.mp h.2).2,map_neg br,LinearMap.neg_apply,
      frob_symm A,frob_br,ContinuousLinearMap.adjoint_adjoint,br_skew X]
  rw [e]
  have z : br (X†) Y = A + dot α X Y • (coroot α).val := (sub_add_cancel _ _).symm
  rw [z,map_add,map_smul,d.orthogonal h,smul_zero,add_zero]

theorem pairing (μ : T →ₗ[ℝ] ℝ)
    (u : X ∈ rootSpace M T (-α)) (v : Y ∈ rootSpace M T (-α)) :
    frob X (response μ α Y X) =
      frob (Strings.rotation α X Y) (Strings.rotation α X Y) +
        ((2 * μ (coroot α) - 2) * factor α) * (frob X Y)^2 := by
  rw [response_apply,map_add,rotation_square d u v,map_smul,dot_apply,smul_eq_mul]
  ring

theorem positive (p : 2 < μ (coroot α)) (u : X ∈ rootSpace M T (-α))
    (v : Y ∈ rootSpace M T (-α)) :
    0 ≤ frob X (response μ α Y X) ∧ (frob X (response μ α Y X) = 0 → dot α Y X = 0) := by
  rw [pairing d μ u v]
  have h := mul_pos (show 0 < 2 * μ (coroot α) - 2 by linarith) (factor_pos d.ne)
  have k := mul_nonneg h.le (sq_nonneg (frob X Y))
  refine ⟨add_nonneg (frob_nonneg _) k,fun e => ?_⟩
  have q := (add_eq_zero_iff_of_nonneg (frob_nonneg _) k).mp e
  have b := sq_eq_zero_iff.mp ((mul_eq_zero.mp q.2).resolve_left h.ne')
  rw [dot_symm,dot_apply,b,mul_zero]

end Quadratic

end QINilpotent.PaperII.Short
