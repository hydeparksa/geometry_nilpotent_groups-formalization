module

public import QINilpotent.PaperI.ScaleLayers.Weights

/-! Intrinsic dilations and their inverses. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)

noncomputable def dil (t : ℝ) : L →ₗ[ℝ] L := P.weights fun i => t^(i+1)

theorem pr_dil (t : ℝ) (i : ℕ) (x : L) :
    P.pr i (P.dil t x) = t^(i+1) • P.pr i x := P.pr_weights _ _ _

theorem dil_pr (t : ℝ) (i : ℕ) (x : L) :
    P.dil t (P.pr i x) = t^(i+1) • P.pr i x := by
  apply P.ext
  intro j _
  rw [pr_dil,map_smul]
  by_cases he : j = i
  · rw [he]
  · rw [P.pr_ne he,smul_zero,smul_zero]

theorem dil_dil (t s : ℝ) (x : L) : P.dil t (P.dil s x) = P.dil (t*s) x := by
  apply P.ext
  intro i _
  rw [pr_dil,pr_dil,pr_dil,smul_smul,mul_pow]

@[simp] theorem dil_one (x : L) : P.dil 1 x = x := by
  apply P.ext
  intro i _
  rw [pr_dil,one_pow,one_smul]

@[simp] theorem dil_zero (x : L) : P.dil 0 x = 0 := by
  apply P.ext
  intro i _
  rw [pr_dil,zero_pow (Nat.succ_ne_zero _),zero_smul,map_zero]

theorem cancel {t : ℝ} (ht : t ≠ 0) (x : L) : P.dil t (P.dil t⁻¹ x) = x := by
  rw [dil_dil,mul_inv_cancel₀ ht,dil_one]

theorem inv_cancel {t : ℝ} (ht : t ≠ 0) (x : L) : P.dil t⁻¹ (P.dil t x) = x := by
  rw [dil_dil,inv_mul_cancel₀ ht,dil_one]

theorem dil_mem (t : ℝ) {j : ℕ} {x : L} (h : x ∈ series C j) :
    P.dil t x ∈ series C j := P.weights_mem _ h

theorem poly_dil {U : Type*} [AddCommGroup U] [Module ℝ U] {x : U → L} {t : U → ℝ}
    (ht : PolynomialMap t) (hx : PolynomialMap x) :
    PolynomialMap (fun u => P.dil (t u) (x u)) :=
  P.poly_weights (a := fun u i => (t u)^(i+1)) (fun _ => ht.pow _) hx

end Split

end QINilpotent.PaperI.Scaling
