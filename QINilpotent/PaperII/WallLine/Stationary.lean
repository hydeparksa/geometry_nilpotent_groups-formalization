module

public import QINilpotent.PaperII.WallLine.Direction

/-! At a maximum of the scalar product with X, a unit
lowering Y equals X unless the entire root space is a line. The
first variation gives collinearity and the second excludes an
antipodal maximum in every higher dimension. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {d : Data G D μ α}

def Maximal (G : Subgroup (V ≃ₗ[ℝ] V)) (α : T →ₗ[ℝ] ℝ) (X Y : V →L[ℝ] V) :=
  ∀ Z ∈ rootSpace G T (-α), ∀ s, frob X (turn (rotation α Z Y) Y s) ≤ frob X Y

namespace Data
variable (d : Data G D μ α)
include d

theorem collinear (u : UnitLowering G α X) (v : UnitLowering G α Y)
    (m : Maximal G α X Y) : X = dot α X Y • Y := by
  have eq (Z) (h : Z ∈ rootSpace G T (-α)) :
      dot α X Z = dot α Z Y * dot α X Y := by
    have e : dot α X (br (rotation α Z Y) Y) = 0 := by
      rw [dot_apply,first_variation (m Z h),mul_zero]
    rw [mult_reduced d.toChamber d.ne d.reduced h v.1 v.1,v.2,one_smul,
      map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul] at e
    linarith
  have a := eq X u.1
  by_contra f
  have t := dot_pos d.ne (sub_ne_zero.mpr f)
  rw [map_sub (dot α),LinearMap.sub_apply,map_smul (dot α),LinearMap.smul_apply,
    map_sub,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    dot_symm α Y X,v.2] at t
  nlinarith

theorem antipodal (v : UnitLowering G α Y) (m : Maximal G α (-Y) Y) :
    ∀ Z ∈ rootSpace G T (-α), Z = dot α Z Y • Y := by
  intro Z h
  have k := second_variation (skew_adj d.toChamber d.ne h v.1) (m Z h)
  rw [map_neg,map_neg frob,LinearMap.neg_apply,neg_nonneg] at k
  have z := frob_zero (le_antisymm k (frob_nonneg _))
  rw [mult_reduced d.toChamber d.ne d.reduced h v.1 v.1,v.2,one_smul] at z
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_left two_ne_zero)

theorem parallel (u : UnitLowering G α X) (v : UnitLowering G α Y)
    (m : Maximal G α X Y) :
    Y = X ∨ (Y = -X ∧ ∀ Z ∈ rootSpace G T (-α), Z = dot α Z X • X) := by
  have e := d.collinear u v m
  have r := u.2
  conv_lhs at r => arg 2; rw [e]
  rw [map_smul,smul_eq_mul] at r
  rcases sq_eq_one_iff.mp (by rw [pow_two]; exact r : dot α X Y ^ 2 = 1) with a|a
  · rw [a,one_smul] at e
    exact .inl e.symm
  rw [a,neg_one_smul] at e
  subst X
  refine .inr ⟨by rw [neg_neg],?_⟩
  intro Z h
  rw [map_neg,neg_smul,smul_neg,neg_neg]
  exact d.antipodal v m Z h

end Data

end QINilpotent.PaperII.WallLine
