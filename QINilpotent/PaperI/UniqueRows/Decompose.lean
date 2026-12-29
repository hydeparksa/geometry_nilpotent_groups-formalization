module

public import QINilpotent.PaperI.UniqueRows.Regular

/-! A row annihilating the passive kernel contracts through the active coordinates alone. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise
open OneThird

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U : Type*} [AddCommGroup U] [Module ℝ U] {V : Piece N (second N) U}
    {f : Dual ℝ H} {n : ℕ} (D : Diagonal V f n)
    {W E : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : U →ₗ[ℝ] U →ₗ[ℝ] W) (l : Dual ℝ W)
    (sk : ∀ a b, β a b = -β b a)
    (kill : ∀ a, (∀ i, D.x i a = 0) → ∀ b, l (β a b) = 0)
include kill

theorem left (a b : U) : l (β a b) = ∑ i, D.x i a * l (β (D.u i) b) := by
  have he := kill (a - ∑ i, D.x i a • D.u i) (fun j => by
    simp [map_sum,D.dual]) b
  simp only [map_sub,map_sum,map_smul,LinearMap.sub_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul] at he
  exact sub_eq_zero.mp he

include sk

theorem expand_form (a b : U) :
    l (β a b) = ∑ i, ∑ j, (D.x i a * D.x j b) * l (β (D.u i) (D.u j)) := by
  rw [left D β l kill]
  apply Finset.sum_congr rfl
  intro i _
  rw [sk,map_neg,left D β l kill,← Finset.sum_neg_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [sk (D.u j),map_neg]
  ring

theorem expand_pair [FiniteDimensional ℝ U] (p q : Values U E) :
    l (pair β p q) = ∑ i, ∑ j, ⟪p (D.x i),q (D.x j)⟫ * l (β (D.u i) (D.u j)) := by
  induction p using Mark.induction with
  | zero => simp
  | add p p' hp hp' =>
    simp only [map_add,LinearMap.add_apply,inner_add_left,hp,hp',add_mul,Finset.sum_add_distrib]
  | pure u t =>
    induction q using Mark.induction with
    | zero => simp
    | add q q' hq hq' =>
      simp only [map_add,LinearMap.add_apply,inner_add_right,hq,hq',add_mul,Finset.sum_add_distrib]
    | pure v s =>
      rw [on_simple,map_smul,expand_form D β l sk kill]
      simp only [simple_apply,real_inner_smul_left,real_inner_smul_right,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end QINilpotent.PaperI.Ambiguity
