module

public import QINilpotent.PaperI.OuterGraded.Leibniz

/-! Intertwining derivations on degree one suffices. -/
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
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    {R : M →ₗ[ℝ] M} (k : Derives d R)

include h k

theorem Derives.intertwine (Φ : L →L[ℝ] M)
    (br : ∀ x y, Φ (P.br 0 x y) = Q.br 0 (Φ x) (Φ y))
    (first : ∀ x, Φ (P.pr 0 (T x)) = Q.symbol R (Φ (P.pr 0 x))) (y : L) :
    Φ (P.symbol T y) = Q.symbol R (Φ y) := by
  let W := LinearMap.ker (Φ.toLinearMap.comp (P.symbol T) - (Q.symbol R).comp Φ.toLinearMap)
  have he (z : L) : z ∈ W ↔ Φ (P.symbol T z) = Q.symbol R (Φ z) :=
    LinearMap.mem_ker.trans sub_eq_zero
  have ha (x : L) : P.pr 0 x ∈ W := by
    rw [he,h.symbol_pr P (show x ∈ series C 0 from Submodule.mem_top)]
    exact first _
  have hb (x z : L) : Φ (P.chart.ad x z) = Q.chart.ad (Φ x) (Φ z) := by
    rw [P.chart_ad,Q.chart_ad,br]
  have hw : W = ⊤ := by
    apply P.generate ha
    intro x z hz
    rw [he,h.symbol P,map_add,hb,hb,hb,(he _).mp (ha x),(he _).mp hz,k.symbol Q]
  exact (he _).mp (hw.symm ▸ (Submodule.mem_top : y ∈ (⊤ : Submodule ℝ L)))

end QINilpotent.PaperI.Scaling
