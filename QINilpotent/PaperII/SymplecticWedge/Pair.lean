module

public import QINilpotent.PaperII.FaceVolume.TwoStep

/-! Exterior multiplication by a decomposable bivector. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open scoped Submodule

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {u v w y z : L} {M N : Submodule ℝ L}
    {C : Chain L n} {p : Fin n → L} {A : L →L[ℝ] L}
    {x a b c d : L} {r t : ℝ} {w₀ : Fin 6 → L}
namespace Bivector

noncomputable def pair (x y : L) {n : ℕ} (C : Chain L n) : Chain L (n+2) :=
  insertAt _ x (insertAt _ y C)

theorem swap (x y z : L) (C : Chain L n) :
    pair x y (insertAt _ z C) = insertAt _ z (pair x y C) := by
  rw [pair,insert_swap y z,chain_neg,map_smul,insert_swap x z,chain_neg,smul_smul,
    neg_one_mul,neg_neg,one_smul,pair]

theorem commute (x y z w : L) (C : Chain L n) :
    pair x y (pair z w C) = pair z w (pair x y C) := by
  change pair x y (insertAt _ z (insertAt _ w C)) = _
  rw [swap,swap]; rfl

theorem square (x y : L) (C : Chain L n) : pair x y (pair x y C) = 0 := by
  change pair x y (insertAt _ x (insertAt _ y C)) = _
  rw [swap,pair,insert_twice]

theorem natural (A : L →L[ℝ] L) (x y : L) (C : Chain L n) :
    pushChain A _ (pair x y C) = pair (A x) (A y) (pushChain A _ C) := by
  rw [pair,push_insert,push_insert,pair]

theorem shear_left (x y z : L) (t : ℝ) (C : Chain L n) :
    pair (x+t • z) y C = pair x y C + t • pair z y C := by
  rw [pair,insert_add,insert_scale]; rfl

theorem shear_right (x y z : L) (t : ℝ) (C : Chain L n) :
    pair x (y+t • z) C = pair x y C + t • pair x z C := by
  rw [pair,insert_add,insert_scale,map_add,map_smul]; rfl

theorem scale (x y : L) (r t : ℝ) (C : Chain L n) :
    pair (r • x) (t • y) C = (r*t) • pair x y C := by
  rw [pair,insert_scale,insert_scale,map_smul,smul_smul,pair]

theorem self (x : L) (C : Chain L n) : pair x x C = 0 := insert_twice _ _

theorem mem (hx : x ∈ M) (hy : y ∈ M) (h : C ∈ part M n) :
    pair x y C ∈ part M (n+2) := insert_mem hx (insert_mem hy h)

end Bivector

end QINilpotent.PaperII.Higher
