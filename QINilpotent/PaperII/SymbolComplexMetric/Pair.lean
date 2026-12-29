module

public import QINilpotent.PaperII.SymbolComplexMetric.Bar

/-! Positive Hermitian forms obtained from real Euclidean pairings, including the trace pairing. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest
open scoped TensorProduct ComplexConjugate

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]

structure RealPair (E : Type*) [AddCommGroup E] [Module ℝ E] where
  b : E →ₗ[ℝ] Dual ℝ E
  swap : ∀ x y, b x y = b y x
  pos : ∀ x, x ≠ 0 → 0 < b x x

namespace RealPair
variable (B : RealPair E)

noncomputable def bil := extC₂ ((LinearMap.compRight ℝ Complex.ofRealCLM.toLinearMap).comp B.b)
noncomputable def h (x : Vec E) : Dual ℂ (Vec E) := B.bil (bar x)

theorem bil_inc (x y : E) : B.bil (inc x) (inc y) = B.b x y := by
  rw [bil,extC₂_inc,extC_inc]
  rfl

theorem h_inc (x y : E) : B.h (inc x) (inc y) = B.b x y := by rw [h,bar_inc,B.bil_inc]

theorem h_add (x y : Vec E) : B.h (x+y) = B.h x + B.h y := by rw [h,bar_add,map_add]; rfl

theorem h_smul (t : ℂ) (x : Vec E) : B.h (t • x) = conj t • B.h x := by
  rw [h,bar_smul,map_smul]; rfl

theorem h_zero : B.h 0 = 0 := by
  rw [h,bar,map_zero,map_zero,map_zero,map_zero,smul_zero,sub_zero,map_zero]

theorem h_sym (x y : Vec E) : conj (B.h x y) = B.h y x := by
  induction x using vec_induction with
  | add v w p q =>
    rw [B.h_add,LinearMap.add_apply,map_add,p,q,map_add]
  | mul t v p =>
    rw [B.h_smul,LinearMap.smul_apply,smul_eq_mul,map_mul,p,starRingEnd_self_apply,map_smul,
      smul_eq_mul]
  | real v =>
    induction y using vec_induction with
    | real w => rw [B.h_inc,B.h_inc,B.swap,Complex.conj_ofReal]
    | add x y p q => rw [map_add,map_add,p,q,B.h_add,LinearMap.add_apply]
    | mul t x r => rw [map_smul,smul_eq_mul,map_mul,r,B.h_smul,LinearMap.smul_apply,smul_eq_mul]

theorem h_self (x : Vec E) : B.h x x = ((B.b (re x) (re x) + B.b (im x) (im x) : ℝ) : ℂ) := by
  conv => lhs; rw [← expansion x]
  simp only [B.h_add,B.h_smul,Complex.conj_I,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,B.h_inc,smul_eq_mul,Complex.ofReal_add]
  rw [B.swap (re x) (im x)]
  linear_combination - ((B.b (im x) (im x) : ℝ) : ℂ) * Complex.I_sq

theorem b_nonneg (x : E) : 0 ≤ B.b x x := by
  by_cases n : x = 0
  · rw [n,map_zero]
  exact (B.pos _ n).le

theorem h_nonneg (x : Vec E) : 0 ≤ (B.h x x).re := by
  rw [B.h_self,Complex.ofReal_re]
  exact add_nonneg (B.b_nonneg _) (B.b_nonneg _)

theorem h_pos {x : Vec E} (n : x ≠ 0) : 0 < (B.h x x).re := by
  rw [B.h_self,Complex.ofReal_re]
  by_cases u : re x = 0
  · have z : im x ≠ 0 := fun t => n (by rw [← expansion x,u,t,map_zero,smul_zero,zero_add])
    exact add_pos_of_nonneg_of_pos (B.b_nonneg _) (B.pos _ z)
  exact add_pos_of_pos_of_nonneg (B.pos _ u) (B.b_nonneg _)

theorem h_ne {x : Vec E} (n : x ≠ 0) : B.h x x ≠ 0 := fun t =>
  (B.h_pos n).ne (by rw [t,Complex.zero_re])

theorem h_eq_zero {x : Vec E} (t : ∀ y, B.h x y = 0) : x = 0 :=
  of_not_not fun n => B.h_ne n (t x)

end RealPair

end SymbolComplex

end QINilpotent.PaperII
