module

public import QINilpotent.PaperII.Edge.Two

/-! A double-root contribution is orthogonal to the repeated
lowering. After moving both brackets across the pairing only a
skew neutral action remains. -/
@[expose] public section
namespace QINilpotent.PaperII.Edge
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}

theorem lower_ne (c : Chamber G D) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-β)) (n : X ≠ 0) (k : Y ≠ 0) (d : β (sharp T α) < 0) :
    br X Y ≠ 0 := by
  intro z
  have e := mult_norm c a b
  rw [z,map_zero,zero_sub] at e
  have q := mul_pos (mul_pos (neg_pos.mpr d) (frob_pos n)) (frob_pos k)
  exact q.not_ge (e ▸ neg_nonpos.mpr (frob_nonneg _))

theorem skew_zero (h : X† = -X) (Y : V →L[ℝ] V) : frob Y (br X Y) = 0 := by
  have t := frob_br X Y Y
  rw [frob_symm _ Y,h,map_neg br,LinearMap.neg_apply,map_neg] at t
  linarith

theorem perpendicular (c : Chamber G D) (h : α ≠ 0)
    (x : X ∈ rootSpace G T (-α)) (z : Z ∈ rootSpace G T (-(α+α))) (k : br (X†) Y = 0) :
    frob ((br X ^ 2) Y) (br Z Y) = 0 := by
  have u := raised c x z
  rw [add_sub_cancel_right] at u
  have o : dot α X (br (X†) Z) = 0 := by
    rw [dot_apply,← frob_br,br_eq X X,sub_self,map_zero,LinearMap.zero_apply,mul_zero]
  have s := skew_adj c h x u
  rw [rotation,o,zero_smul,sub_zero] at s
  change frob (br X (br X Y)) (br Z Y) = 0
  rw [frob_br X,br_jacobi (X†) Z Y,k,map_zero,add_zero,frob_br X,
    br_jacobi (X†) (br (X†) Z) Y,k,map_zero,add_zero]
  exact skew_zero s _

end QINilpotent.PaperII.Edge
