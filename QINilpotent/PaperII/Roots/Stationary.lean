module

public import QINilpotent.PaperII.Roots.Variation

/-! At a maximum the torus is normalised. The second derivative in the
skew direction of a root is the scalar in red:second. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

theorem stationary (b : B† = B) (m : ∀ s, frob A (turn (br A B) B s) ≤ frob A B) :
    br A B = 0 := by
  have e := first_variation m
  rw [br_skew (br A B),map_neg,frob_symm,frob_br,b,br_skew B A,map_neg,neg_neg] at e
  exact frob_zero e

theorem skew_br (a : A† = A) (b : B† = B) : (br A B)† = -br A B := by
  rw [br_adj,a,b,br_skew]

theorem skew_difference (X : V →L[ℝ] V) : (X - X†)† = -(X - X†) := by
  rw [map_sub,ContinuousLinearMap.adjoint_adjoint,neg_sub]

theorem Torus.skew_root (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (a : X ∈ rootSpace G T α) (H : T) : br (X-X†) H.val = -(α H) • (X+X†) := by
  rw [br_skew,map_sub,a.2 H,(t.adj_root hg p a).2 H,LinearMap.neg_apply,neg_smul,
    sub_neg_eq_add,neg_smul,smul_add]

theorem Torus.frob_opposite (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (a : X ∈ rootSpace G T α) (n : α ≠ 0) : frob X (X†) = 0 := by
  apply t.root_orthogonal _ a (t.adj_root hg p a)
  intro e
  rw [eq_neg_iff_add_eq_zero,← two_smul ℝ] at e
  exact n ((smul_eq_zero.mp e).resolve_left two_ne_zero)

theorem Torus.second_formula (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (a : X ∈ rootSpace G T α) (n : α ≠ 0) (D H : T) :
    -frob (br (X-X†) D.val) (br (X-X†) H.val) = -2 * α D * α H * frob X X := by
  have z := t.frob_opposite hg p a n
  have w : frob (X†) X = 0 := (frob_symm _ _).trans z
  rw [t.skew_root hg p a,t.skew_root hg p a,map_smul frob,LinearMap.smul_apply,
    map_smul,map_add frob,LinearMap.add_apply,map_add,map_add,z,w,frob_adj]
  simp only [smul_eq_mul]
  ring

theorem Torus.second_sign (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (a : X ∈ rootSpace G T α) (n : α ≠ 0) (x : X ≠ 0) (D H : T)
    (m : ∀ s, frob D.val (turn (X-X†) H.val s) ≤ frob D.val H.val) : 0 ≤ α D * α H := by
  have e := t.second_formula hg p a n D H
  have u := neg_nonpos.mpr (second_variation (skew_difference X) m)
  rw [e] at u
  by_contra! h
  have d := mul_pos_of_neg_of_neg (by norm_num : (-2 : ℝ) < 0) h
  rw [← mul_assoc] at d
  exact u.not_gt (mul_pos d (frob_pos x))

end QINilpotent.PaperII.Roots
