module

public import QINilpotent.PaperII.DoubleWall.Highest

/-! Paper II §12, mult:simple. All repeated unit lowerings
have strictly positive pairings. Their sum cannot vanish, even if
the given family of directions is not orthogonal. -/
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
variable (d : ActivePair G D μ α)
include d

theorem ActivePair.square_pair (u : X ∈ rootSpace G T (-α)) (v : UnitLowering G α Y)
    (m : x ∈ hSpace T μ) :
    ⟪X (X x),Y (Y x)⟫ =
      (2 * dot α X X + 2 * (μ (coroot α) - 2) * dot α X Y ^ 2 +
        4 * dot (α+α) (cross X Y) (cross X Y)) * (μ (coroot α) * ‖x‖^2) := by
  have p := (Strings.neutral d.toChamber d.ne u v.1).1
  have b := root_bracket d.closed p v.1
  rw [zero_add] at b
  rw [← ContinuousLinearMap.adjoint_inner_right,d.raise_square u v.1 m,
    inner_add_right,real_inner_smul_right,d.pairing u b m,d.pairing u v.1 m,d.sectional u v]
  ring

theorem ActivePair.positive (u : UnitLowering G α X) (v : UnitLowering G α Y)
    (m : x ∈ hSpace T μ) (k : x ≠ 0) : 0 < ⟪X (X x),Y (Y x)⟫ := by
  rw [d.square_pair u.1 v m,u.2]
  have p := d.four
  have l : 0 < μ (coroot α) := by linarith
  have t : 0 ≤ μ (coroot α) - 2 := by linarith
  have z : 0 ≤ dot (α+α) (cross X Y) (cross X Y) := by
    rw [dot_apply]
    exact mul_nonneg (factor_pos (ne_of_positive d.long)).le (frob_nonneg _)
  have w := norm_pos_iff.mpr k
  positivity

theorem ActivePair.sum_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → V →L[ℝ] V) (u : ∀ j, UnitLowering G α (U j))
    (m : x ∈ hSpace T μ) (k : x ≠ 0) : ∑ j, U j (U j x) ≠ 0 := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have p : 0 < ⟪U j (U j x),∑ l, U l (U l x)⟫ := by
    rw [inner_sum]
    exact Finset.sum_pos (fun l _ => d.positive (u j) (u l) m k) Finset.univ_nonempty
  intro h
  rw [h,inner_zero_right] at p
  exact lt_irrefl _ p

end QINilpotent.PaperII.DoubleWall
