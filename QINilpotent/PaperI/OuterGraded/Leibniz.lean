module

public import QINilpotent.PaperI.OuterGraded.Symbol

/-! The derivation rule descends to the associated graded algebra. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) {T : L →ₗ[ℝ] L}
variable (h : Derives e T)
variable [FiniteDimensional ℝ L]

include h

theorem Derives.on_symbols {i j : ℕ} {x y : L} (hx : x ∈ series C i) (hy : y ∈ series C j) :
    P.symbol T (P.chart.ad (P.pr i x) (P.pr j y)) =
    P.chart.ad (P.symbol T (P.pr i x)) (P.pr j y) +
    P.chart.ad (P.pr i x) (P.symbol T (P.pr j y)) := by
  rw [P.ad_symbol hx hy,h.symbol_pr P (ad_series C hx hy),h.symbol_pr P hx,h.symbol_pr P hy,
    P.ad_symbol (h.preserves C hx) hy,P.ad_symbol hx (h.preserves C hy),h,map_add]

theorem Derives.symbol : Derives P.chart (P.symbol T) := by
  have hh (i j : ℕ) (x y : L) :
      P.symbol T (P.chart.ad (P.pr i x) (P.pr j y)) =
      P.chart.ad (P.symbol T (P.pr i x)) (P.pr j y) +
      P.chart.ad (P.pr i x) (P.symbol T (P.pr j y)) := by
    simpa only [P.pr_pr] using h.on_symbols P (P.pr_mem i x) (P.pr_mem j y)
  intro x y
  rw [← P.sum x,← P.sum y]
  simp only [map_sum,sum_apply,hh,Finset.sum_add_distrib]

end QINilpotent.PaperI.Scaling
