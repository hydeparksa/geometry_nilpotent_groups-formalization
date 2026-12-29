module

public import QINilpotent.Common.BCHThree

/-! A class-three bracket and its exponential product. The construction
will be applied to the three layers attached to a skew cyclic tensor. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module
open scoped ContDiff

structure Three (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] where
  br : L →ₗ[ℝ] L →ₗ[ℝ] L
  skew : ∀ x y, br x y = -br y x
  cyclic : ∀ x y z, br x (br y z) + br y (br z x) + br z (br x y) = 0
  stop : ∀ x y z w, br x (br y (br z w)) = 0

namespace Three
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (B : Three L)

theorem self (x : L) : B.br x x = 0 := by
  apply (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
  rw [two_smul]
  exact eq_neg_iff_add_eq_zero.mp (B.skew x x)

theorem jacobi (x y z : L) :
    B.br y (B.br x z) = B.br x (B.br y z) + B.br z (B.br x y) := by
  have h := B.cyclic x y z
  rw [B.skew z x,map_neg] at h
  rw [add_right_comm,add_neg_eq_zero] at h
  exact h.symm

theorem double (x y z w : L) : B.br (B.br x y) (B.br z w) = 0 := by
  have h := B.cyclic (B.br x y) z w
  rw [B.skew (B.br x y) z,map_neg,B.stop,B.stop,neg_zero,add_zero,add_zero] at h
  exact h

noncomputable def prod (x y : L) :=
  x + y + (1/2 : ℝ) • B.br x y +
    (1/12 : ℝ) • (B.br x (B.br x y) - B.br y (B.br x y))

theorem br_prod (x y z : L) :
    B.br x (B.prod y z) = B.br x y + B.br x z + (1/2 : ℝ) • B.br x (B.br y z) := by
  simp only [prod,map_add,map_smul,map_sub,B.stop,sub_zero,smul_zero,add_zero]

theorem prod_br (x y z : L) :
    B.br (B.prod x y) z = B.br x z + B.br y z - (1/2 : ℝ) • B.br z (B.br x y) := by
  rw [B.skew,B.br_prod,B.skew z x,B.skew z y]
  abel

end Three

end QINilpotent.PaperI.Geometry.Free
