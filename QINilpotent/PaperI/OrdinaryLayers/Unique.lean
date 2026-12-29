module

public import QINilpotent.PaperI.OrdinaryLayers.Ordinary

/-! The first marking determines the entire graded map. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C)
variable [FiniteDimensional ℝ L]
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

omit [FiniteDimensional ℝ M] in
theorem unique_on_first (Φ Ψ : L →L[ℝ] M)
    (h : ∀ x y, Φ (P.br 0 x y) = Q.br 0 (Φ x) (Φ y))
    (k : ∀ x y, Ψ (P.br 0 x y) = Q.br 0 (Ψ x) (Ψ y))
    (eq : ∀ x, Φ (P.pr 0 x) = Ψ (P.pr 0 x)) : Φ = Ψ := by
  let W := LinearMap.ker (Φ.toLinearMap - Ψ.toLinearMap)
  have he (z : L) : z ∈ W ↔ Φ z = Ψ z := LinearMap.mem_ker.trans sub_eq_zero
  have hw : W = ⊤ := by
    refine P.generate (fun x => (he _).mpr (eq x)) ?_
    intro x z hz
    rw [he,P.chart_ad,h,k,eq,(he _).mp hz]
  exact ContinuousLinearMap.ext fun y => (he _).mp (by rw [hw]; exact Submodule.mem_top)

end QINilpotent.PaperI.Scaling
