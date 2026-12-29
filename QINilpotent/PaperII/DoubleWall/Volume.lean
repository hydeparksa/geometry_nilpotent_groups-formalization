module

public import QINilpotent.PaperII.DoubleWall.Fourth

/-! Paper II §12. The Clifford product of an oriented triple
acts as minus the identity on the four indicated directions
and as the identity on the remaining directions of the line. -/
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
variable {C W : V →L[ℝ] V}

theorem Pair.pass (d : Pair G D α) (a : A ∈ rootSpace G T (-(α+α)))
    (z : Z ∈ rootSpace G T (-(α+α))) (u : X ∈ rootSpace G T (-α)) :
    cliff A (cliff Z X) =
      -(2 * dot (α+α) A Z) • X - cliff Z (cliff A X) :=
  eq_sub_of_add_eq (d.anticommutator z a u)

variable (t : Triple G α X A B C) (d : Pair G D α)
include t d

theorem Triple.volume :
    cliff A (cliff B (cliff C X)) = -X := by
  rw [Triple.bc_prod d t,d.square t.a.1 t.u.1,t.a.2,neg_one_smul]

theorem Triple.long_volume (z : Z ∈ rootSpace G T (-(α+α))) :
    cliff A (cliff B (cliff C (cliff Z X))) = cliff Z X - (2 : ℝ) •
      (dot (α+α) A Z • cliff A X + dot (α+α) B Z • cliff B X +
        dot (α+α) C Z • cliff C X) := by
  have v := d.short_mem t.c.1 t.u.1
  rw [d.pass t.c.1 z t.u.1,map_sub,map_smul,d.pass t.b.1 z v,
    map_sub,map_smul,map_sub,map_smul,d.pass t.a.1 z (d.short_mem t.b.1 v),
    t.volume d,t.prod,Triple.bc_prod d t,← neg_eq_iff_eq_neg.mpr (d.anticommute t.c.1 t.a.1
      ((dot_symm _ _ _).trans t.ac) t.u.1),Triple.ca_prod d t,map_neg]
  module

theorem Triple.action (f : Fourth G α A B C W) (v : Y ∈ rootSpace G T (-α)) :
    cliff A (cliff B (cliff C Y)) = Y - (2 : ℝ) •
      (dot α X Y • X + dot α (cliff A X) Y • cliff A X + dot α (cliff B X) Y • cliff B X +
        dot α (cliff C X) Y • cliff C X) := by
  conv_lhs => rw [t.expand d f v]
  simp only [map_add,map_smul]
  rw [t.volume d,t.long_volume d (d.long_mem t.u.1 v),dot_symm _ A,dot_symm _ B,
    dot_symm _ C,pair_cross,pair_cross,pair_cross]
  conv_rhs => lhs; rw [t.expand d f v]
  module

end QINilpotent.PaperII.DoubleWall
