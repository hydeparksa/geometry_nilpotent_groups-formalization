module

public import QINilpotent.PaperII.NeutralGroup.Reverse

/-! A simultaneous reversal of the generators is impossible
in long dimensions three and seven. In dimension seven the
Clifford line through a single unit already fills the space. -/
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
variable (d : Pair G D α)
    {R : Module.End ℝ (rootSpace G T (-α))}
    {L : Module.End ℝ (rootSpace G T (-(α+α)))}
    (g : ∀ z, R * d.system.J z = -(d.system.J z * R))
include g

theorem Pair.flip_unit (r : 1 < multiplicity G (α+α))
    (u : UnitLowering G α X) (a : UnitLowering G (α+α) A) :
    let Y := (R ⟨X,u.1⟩).val
    dot α Y X = 0 ∧ dot α (cliff A X) Y = 0 := by
  obtain ⟨B,b,o⟩ := second_unit d.long r A
  obtain ⟨_,t⟩ := d.triple u a b o
  exact d.flip_perp g t

theorem Pair.no_reverse (r : 1 < multiplicity G (α+α)) (h : d.system.short.Orthogonal R) :
    False := by
  obtain ⟨X,u⟩ := unit_exists d.short
  let Y := R ⟨X,u.1⟩
  have n : Y.val ≠ 0 := by
    have e : dot α Y.val Y.val = 1 := (h ⟨X,u.1⟩ ⟨X,u.1⟩).trans u.2
    exact UnitLowering.ne (G := G) (α := α) ⟨Y.property,e⟩
  obtain ⟨A,a⟩ := unit_exists d.long
  rcases d.multiplicities with ⟨k,_⟩|⟨k,_⟩|⟨k,_⟩
  · omega
  · obtain ⟨B,b,o⟩ := second_unit d.long r A
    obtain ⟨C,t⟩ := d.triple u a b o
    have e : cliff A (cliff B (cliff C Y.val)) = Y.val := d.flip_volume g t
    rw [t.minus_id d k Y.property] at e
    apply n
    apply smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0)
    dsimp only
    linear_combination (norm := module) -e
  have e := d.expand (by omega) u Y.property
  have z : cross X Y.val = 0 := by
    by_contra f
    have l := ne_of_positive d.long
    have m := Strings.normalise l (d.long_mem u.1 Y.property) f
    have w : dot α (cliff _ X) Y.val = 0 := (d.flip_unit g r u m).2
    rw [← pair_cross,map_smul,smul_eq_mul] at w
    have p := dot_pos l f
    exact (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr p)) p).ne' w
  have b : dot α Y.val X = 0 := (d.flip_unit g r u a).1
  rw [dot_symm α X,b,z,zero_smul,map_zero cliff,LinearMap.zero_apply,zero_add] at e
  exact n e

end QINilpotent.PaperII.DoubleWall
