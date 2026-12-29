module

public import QINilpotent.PaperII.DoubleWall.Line

/-! Paper II §12. Transport the product at u to the orthogonal
complement of its Clifford line. On this complement the rotation
K(u,J_b u) acts as −2J_b. -/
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

theorem Pair.off_line (u : UnitLowering G α X) (v : Y ∈ rootSpace G T (-α))
    (h : Apart α X Y) (b : UnitLowering G (α+α) B) :
    br (rotation α X (cliff B X)) Y = (-2 : ℝ) • cliff B Y := by
  rw [d.rotation_action u.1 (d.short_mem b.1 u.1) v,h.dot_zero,h.orth,
    (d.line u v h b).vanish,h.flip.vanish,d.splitting u b.1,
    map_zero cliff,LinearMap.zero_apply,LinearMap.zero_apply]
  module

theorem Pair.transport (u : UnitLowering G α X) (v : Y ∈ rootSpace G T (-α))
    (h : Apart α X Y) (a : UnitLowering G (α+α) A) (b : UnitLowering G (α+α) B)
    (o : dot (α+α) A B = 0) :
    cliff A (cliff B Y) = cliff (cross (cliff A X) (cliff B X)) Y := by
  have w := d.short_mem b.1 u.1
  have t := equivariant (skew_adj d.toChamber d.ne u.1 w) A Y
  rw [d.off_line u (d.short_mem a.1 v) (d.line_right u v h a) b,d.rotate_long w a.1,
    d.off_line u v h b,dot_symm α X,perpendicular,zero_smul,zero_sub,
    ← cross_swap (cliff B X) (cliff A X),map_smul cliff,LinearMap.smul_apply,
    map_smul,← neg_eq_iff_eq_neg.mpr (d.anticommute a.1 b.1 o v)] at t
  apply smul_right_injective _ (by norm_num : (4 : ℝ) ≠ 0)
  dsimp only
  linear_combination (norm := module) t

end QINilpotent.PaperII.DoubleWall
