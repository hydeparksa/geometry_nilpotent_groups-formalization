module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Basic.Real.Basic

/-! Formal real differential operators. We work in the free associative
algebra, so the adjoint reverses products and negates every letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module MulOpposite
open FreeAlgebra (lift lift_ι_apply)


abbrev Operator (ι : Type*) := FreeAlgebra ℝ ι

namespace Operator
variable {ι : Type*}

noncomputable def adj : Operator ι →ₗ[ℝ] Operator ι where
  toFun P := unop (lift ℝ (fun i : ι => op (-FreeAlgebra.ι ℝ i)) P)
  map_add' P Q := by rw [map_add,unop_add]
  map_smul' t P := by rw [map_smul,unop_smul,RingHom.id_apply]

theorem adj_mul (P Q : Operator ι) : adj (P*Q) = adj Q * adj P := by
  change unop (lift ℝ (fun i : ι => op (-FreeAlgebra.ι ℝ i)) (P*Q)) = _
  rw [map_mul,unop_mul]
  rfl

theorem adj_one : adj (1 : Operator ι) = 1 := by
  change unop (lift ℝ (fun i : ι => op (-FreeAlgebra.ι ℝ i)) (1 : Operator ι)) = _
  rw [map_one,unop_one]

theorem adj_letter (i : ι) : adj (FreeAlgebra.ι ℝ i) = -FreeAlgebra.ι ℝ i := by
  change unop (lift ℝ (fun i : ι => op (-FreeAlgebra.ι ℝ i)) (FreeAlgebra.ι ℝ i)) = _
  rw [lift_ι_apply,unop_op]

theorem adj_constant (r : ℝ) :
    adj (algebraMap ℝ (Operator ι) r) = algebraMap ℝ (Operator ι) r := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,adj_one]

theorem adj_pow (P : Operator ι) (n : ℕ) : adj (P^n) = (adj P)^n := by
  change unop (lift ℝ (fun i : ι => op (-FreeAlgebra.ι ℝ i)) (P^n)) = _
  rw [map_pow,unop_pow]
  rfl

theorem adj_adj (P : Operator ι) : adj (adj P) = P := by
  induction P using FreeAlgebra.induction with
  | grade0 t => rw [adj_constant,adj_constant]
  | grade1 i => rw [adj_letter,map_neg,adj_letter,neg_neg]
  | mul P Q ih jh => rw [adj_mul,adj_mul,ih,jh]
  | add P Q ih jh => rw [map_add,map_add,ih,jh]

theorem square_self (P : Operator ι) (n : ℕ) : adj ((adj P * P)^n) = (adj P * P)^n := by
  rw [adj_pow,adj_mul,adj_adj]

end Operator

end QINilpotent.PaperI.Estimates
