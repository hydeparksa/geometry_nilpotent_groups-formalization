module

public import QINilpotent.PaperI.OuterGraded.Filtered

/-! The induced map of a filtration-preserving derivation in split coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) {T : L →ₗ[ℝ] L}
variable (h : Derives e T)

namespace Split

noncomputable def symbol (T : L →ₗ[ℝ] L) :=
  ∑ i ∈ Finset.range c, (P.pr i).comp (T.comp (P.pr i))

theorem symbol_apply (x : L) : P.symbol T x = ∑ i ∈ Finset.range c, P.pr i (T (P.pr i x)) := by
  simp only [symbol,LinearMap.sum_apply,LinearMap.comp_apply]

theorem symbol_pr (i : ℕ) (x : L) : P.symbol T (P.pr i x) = P.pr i (T (P.pr i x)) := by
  by_cases hi : i < c
  · rw [P.symbol_apply,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),P.pr_pr]
    intro j _ hj
    rw [P.pr_ne hj,map_zero,map_zero]
  · rw [P.pr_stop (le_of_not_gt hi),map_zero,map_zero,map_zero]

end Split

include h in
theorem Derives.symbol_pr {i : ℕ} {x : L} (hx : x ∈ series C i) :
    P.symbol T (P.pr i x) = P.pr i (T x) := by
  rw [P.symbol_pr,h.project P hx]

end QINilpotent.PaperI.Scaling
