module

public import QINilpotent.PaperI.TransportCost.Pair

/-! Bilinear readings of products, including skew and rank one forms. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] {x y z : Values U (Hilbert μ)}
    {B C : U →ₗ[ℝ] Dual ℝ U} {l m : Dual ℝ U}
variable [FiniteDimensional ℝ U]

theorem bi_add (h : Well x) (k : Well y) (B C : U →ₗ[ℝ] Dual ℝ U) :
    bi (B+C) x y = bi B x y + bi C x y := by
  simp only [bi,LinearMap.add_apply,map_add,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => product_add (h _).all (k _).all (k _).all

theorem bi_smul (h : Well x) (k : Well y) (B : U →ₗ[ℝ] Dual ℝ U) (r : ℝ) :
    bi (r • B) x y = r • bi B x y := by
  simp only [bi,LinearMap.smul_apply,map_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => product_smul (h _).all (k _).all r

theorem bi_zero (h : Well x) (k : Well y) : bi 0 x y = 0 := by
  simpa only [zero_smul] using bi_smul h k 0 0

theorem bi_right_add (h : Well x) (k : Well y) (j : Well z) (B : U →ₗ[ℝ] Dual ℝ U) :
    bi B x (y+z) = bi B x y + bi B x z := by
  simp only [bi,LinearMap.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => product_add (h _).all (k _).all (j _).all

theorem bi_right_smul (h : Well x) (k : Well y) (B : U →ₗ[ℝ] Dual ℝ U) (r : ℝ) :
    bi B x (r • y) = r • bi B x y := by
  simp only [bi,LinearMap.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => product_smul (h _).all (k _).all r

theorem bi_right_sub (h : Well x) (k : Well y) (j : Well z) (B : U →ₗ[ℝ] Dual ℝ U) :
    bi B x (y-z) = bi B x y - bi B x z := by
  simp only [bi,LinearMap.sub_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => product_sub (h _).all (k _).all (j _).all

theorem bi_left_sub (h : Well x) (k : Well y) (j : Well z) (B : U →ₗ[ℝ] Dual ℝ U) :
    bi B (x-y) z = bi B x z - bi B y z := by
  simp only [bi,LinearMap.sub_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [product_comm,product_sub (j _).all (h _).all (k _).all,product_comm,product_comm (z _)]

theorem bi_skew (h : Well x) (k : Well y) (sk : ∀ u v, B u v = -B v u) :
    bi B x y = -bi B y x := by
  apply Lp.ext
  filter_upwards [bi_ae B h k,bi_ae B k h,Lp.coeFn_neg (bi B y x)] with ω a b c
  rw [a,c,Pi.neg_apply,b,sk]

theorem bi_rank_one (h : Well x) (k : Well y) (l m : Dual ℝ U) :
    bi (l.smulRight m) x y = product (x l) (y m) := by
  apply Lp.ext
  filter_upwards [bi_ae (l.smulRight m) h k,product_ae (h l).all (k m).all,rep_real x l,
    rep_real y m] with ω a b c d
  rw [a,b,c,d]
  rfl

end QINilpotent.PaperI.Transport
