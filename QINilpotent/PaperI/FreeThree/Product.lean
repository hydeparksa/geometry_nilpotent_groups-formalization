module

public import QINilpotent.PaperI.FreeThree.Bracket

/-! Associativity is precisely where the cyclic identity enters.
Conjugation will identify the bracket recovered from this product. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module
open scoped ContDiff

namespace Three
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (B : Three L)

theorem left (x : L) : B.prod 0 x = x := by simp [prod]

theorem right (x : L) : B.prod x 0 = x := by simp [prod]

theorem line (x : L) (s t : ℝ) : B.prod (s • x) (t • x) = (s+t) • x := by
  simp [prod,add_smul,B.self]

theorem inv (x : L) : B.prod (-x) x = 0 := by simp [prod,B.self]

theorem assoc (x y z : L) : B.prod (B.prod x y) z = B.prod x (B.prod y z) := by
  conv_lhs => rw [prod]
  conv_rhs => rw [prod]
  simp only [B.prod_br,B.br_prod,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,B.stop,B.double,smul_zero,add_zero,sub_zero]
  rw [prod,prod,B.jacobi x y z]
  module

theorem conjugate (x y : L) :
    B.prod (B.prod x y) (-x) = y + B.br x y + (1/2 : ℝ) • B.br x (B.br x y) := by
  rw [prod]
  simp only [B.prod_br,map_neg,map_sub,map_smul,LinearMap.neg_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,B.stop,B.double,
    B.self,B.skew y x,zero_add,neg_neg,neg_zero,smul_zero,sub_zero]
  rw [prod]
  module

end Three

end QINilpotent.PaperI.Geometry.Free
