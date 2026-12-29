module

public import QINilpotent.PaperI.ScaleLayers.Dilation

/-! After dilation, a vector of weight at least k+1 can be divided by t^(k+1) polynomially. -/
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

noncomputable def mono (k : ℕ) (t : ℝ) : L →ₗ[ℝ] L := P.weights fun i => t^(i-k)

theorem mono_scale {k : ℕ} (t : ℝ) {x : L} (hx : x ∈ series C k) :
    t^(k+1) • P.mono k t x = P.dil t x := by
  apply P.ext
  intro i _
  rw [map_smul,pr_dil,mono,pr_weights,smul_smul]
  by_cases hi : i < k
  · rw [P.kill hi hx,smul_zero,smul_zero]
  · rw [← pow_add,show k+1+(i-k) = i+1 by omega]

theorem mono_inv {k : ℕ} {t : ℝ} (ht : t ≠ 0) {x : L} (hx : x ∈ series C k) :
    P.dil t ((t⁻¹)^(k+1) • x) = P.mono k t x := by
  rw [map_smul,← P.mono_scale t hx,inv_pow,inv_smul_smul₀ (pow_ne_zero _ ht)]

theorem mono_limit {k : ℕ} {x : L} (hx : x ∈ series C k) : P.mono k 0 x = P.pr k x := by
  apply P.ext
  intro i _
  rw [mono,pr_weights]
  rcases lt_trichotomy i k with h|h|h
  · rw [P.kill h hx,smul_zero,P.pr_ne h.ne]
  · rw [h,pr_pr,Nat.sub_self,pow_zero,one_smul]
  · rw [zero_pow (Nat.sub_pos_of_lt h).ne',zero_smul,P.pr_ne h.ne']

theorem poly_mono {U : Type*} [AddCommGroup U] [Module ℝ U] {x : U → L} {t : U → ℝ}
    (k : ℕ) (ht : PolynomialMap t) (hx : PolynomialMap x) :
    PolynomialMap (fun u => P.mono k (t u) (x u)) :=
  P.poly_weights (a := fun u i => (t u)^(i-k)) (fun _ => ht.pow _) hx

end Split

end QINilpotent.PaperI.Scaling
