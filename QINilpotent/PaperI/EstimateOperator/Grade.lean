module

public import QINilpotent.PaperI.EstimateOperator.Adjoint

/-! Weighted homogeneity on differential operators, before evaluating the
letters as vector fields or in a unitary representation. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module
open FreeAlgebra (lift lift_ι_apply)

namespace Operator
variable {ι : Type*} {P Q : Operator ι} {a : ι → ℕ} {d m : ℕ}

noncomputable def dilate (a : ι → ℕ) (r : ℝ) : Operator ι →ₐ[ℝ] Operator ι :=
  lift ℝ (fun i => r^a i • FreeAlgebra.ι ℝ i)

theorem dilate_letter (a : ι → ℕ) (r : ℝ) (i : ι) :
    dilate a r (FreeAlgebra.ι ℝ i) = r^a i • FreeAlgebra.ι ℝ i :=
  lift_ι_apply _ _

theorem dilate_adj (a : ι → ℕ) (r : ℝ) (P : Operator ι) :
    dilate a r (adj P) = adj (dilate a r P) := by
  induction P using FreeAlgebra.induction with
  | grade0 t => rw [adj_constant,AlgHom.commutes,adj_constant]
  | grade1 i => rw [adj_letter,map_neg,dilate_letter,map_smul,adj_letter,smul_neg]
  | mul P Q ih jh => rw [adj_mul,map_mul,map_mul,adj_mul,ih,jh]
  | add P Q ih jh => rw [map_add,map_add,map_add,map_add,ih,jh]

def Weighted (a : ι → ℕ) (d : ℕ) (P : Operator ι) : Prop :=
  ∀ r : ℝ, dilate a r P = r^d • P

theorem Weighted.letter (a : ι → ℕ) (i : ι) : Weighted a (a i) (FreeAlgebra.ι ℝ i) :=
  fun r => dilate_letter a r i

theorem Weighted.star (h : Weighted a d P) : Weighted a d (adj P) := by
  intro r
  rw [dilate_adj,h,map_smul]

theorem Weighted.add (h : Weighted a d P) (k : Weighted a d Q) : Weighted a d (P+Q) := by
  intro r
  rw [map_add,h,k,smul_add]

theorem Weighted.sub (h : Weighted a d P) (k : Weighted a d Q) : Weighted a d (P-Q) := by
  intro r
  rw [map_sub,h,k,smul_sub]

theorem Weighted.mul (h : Weighted a d P) (k : Weighted a m Q) : Weighted a (d+m) (P*Q) := by
  intro r
  rw [map_mul,h,k,smul_mul_assoc,mul_smul_comm,smul_smul,pow_add]

theorem Weighted.pow (h : Weighted a d P) (n : ℕ) : Weighted a (d*n) (P^n) := by
  intro r
  rw [map_pow,h,smul_pow,pow_mul]

theorem Weighted.sum {κ : Type*} (s : Finset κ) {f : κ → Operator ι}
    (h : ∀ i ∈ s, Weighted a d (f i)) : Weighted a d (∑ i ∈ s, f i) := by
  intro r
  rw [map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi r

end Operator

end QINilpotent.PaperI.Estimates
