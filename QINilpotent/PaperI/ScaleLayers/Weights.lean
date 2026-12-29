module

public import QINilpotent.PaperI.ScaleLayers.Layers

/-! Diagonal multipliers on the splitting. -/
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

noncomputable def weights (a : ℕ → ℝ) : L →ₗ[ℝ] L := ∑ i ∈ Finset.range c, a i • P.pr i

theorem weights_eq (a : ℕ → ℝ) (x : L) :
    P.weights a x = ∑ i ∈ Finset.range c, a i • P.pr i x := by
  simp only [weights,LinearMap.sum_apply,LinearMap.smul_apply]

theorem pr_weights (a : ℕ → ℝ) (i : ℕ) (x : L) :
    P.pr i (P.weights a x) = a i • P.pr i x := by
  by_cases hi : i < c
  · rw [weights_eq,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · rw [map_smul,pr_pr]
    · intro j _ hj
      rw [map_smul,P.pr_ne (Ne.symm hj),smul_zero]
  · rw [P.pr_stop (le_of_not_gt hi),P.pr_stop (le_of_not_gt hi),smul_zero]

theorem mem_iff (j : ℕ) (x : L) :
    x ∈ series C j ↔ ∀ i < j, P.pr i x = 0 := by
  refine ⟨fun h _ h' => P.kill h' h,fun h => ?_⟩
  have hh : P.head j x = 0 := by
    rw [← sum_lt]
    exact Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.mp hi)
  simpa only [hh,sub_zero] using P.above j x

theorem weights_mem (a : ℕ → ℝ) {j : ℕ} {x : L} (h : x ∈ series C j) :
    P.weights a x ∈ series C j := by
  rw [P.mem_iff]
  intro i hi
  rw [pr_weights,P.kill hi h,smul_zero]

theorem poly_weights {U : Type*} [AddCommGroup U] [Module ℝ U] {x : U → L} {a : U → ℕ → ℝ}
    (ha : ∀ i, PolynomialMap (fun u => a u i)) (hx : PolynomialMap x) :
    PolynomialMap (fun u => P.weights (a u) (x u)) := by
  simp only [weights_eq]
  exact PolynomialMap.sum _ fun i _ => (ha i).smul (hx.map (P.pr i))

end Split

end QINilpotent.PaperI.Scaling
