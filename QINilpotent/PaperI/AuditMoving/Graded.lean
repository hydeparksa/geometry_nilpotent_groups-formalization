module

public import QINilpotent.PaperI.MovingZoom.Theorem
public import QINilpotent.PaperI.Classification.Graph

/-! Paper I §18. A prescribed graded Lie isomorphism supplies exactly the data of a marked cone identification. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open PaperII Scaling Geometry Metric Measure
open scoped NNReal ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)


variable {P Q} (Φ : Identification P Q)
attribute [local instance] gradedMetric graded_left

theorem identification_iff (A : L ≃ₗ[ℝ] M) :
    (∃ Ψ : Identification P Q, Ψ.map = A) ↔
      (∀ x y, A (P.chart.ad x y) = Q.chart.ad (A x) (A y)) ∧
        ∀ x, Q.pr 0 (A x) = A (P.pr 0 x) := by
  constructor
  · rintro ⟨Ψ,rfl⟩
    exact ⟨graded_bracket Ψ,Ψ.first⟩
  rintro ⟨lie,first⟩
  refine ⟨⟨A,?_,first⟩,rfl⟩
  let U := Free.lengthen P.central (Nat.le_max_left c m)
  let V := Free.lengthen Q.central (Nat.le_max_right c m)
  have closed : (U.pairChart V).closedUnder A.toLinearMap.graph := by
    intro x hx y hy
    rw [U.pair_ad,LinearMap.mem_graph_iff]
    rw [LinearMap.mem_graph_iff] at hx hy
    change Q.chart.ad x.2 y.2 = A (P.chart.ad x.1 y.1)
    rw [hx,hy]
    exact (lie _ _).symm
  intro x y
  exact ((A.toLinearMap.mem_graph_iff _).mp ((U.pair V).product_mem closed
    ((A.toLinearMap.mem_graph_iff (x,A x)).mpr rfl)
    ((A.toLinearMap.mem_graph_iff (y,A y)).mpr rfl))).symm

theorem two_ad (P : Split C) (stop : series C 2 = ⊥) (x y : L) :
    P.chart.ad x y = e.ad x y := by
  have one (x : L) : x - P.pr 0 x ∈ series C 1 := by
    rw [P.pr_apply,P.fix (x := x) (i := 0) Submodule.mem_top,sub_sub_cancel]
    exact P.mem _ _
  have red (x y : L) : P.chart.ad x y = P.chart.ad x (P.pr 0 y) := by
    have h := P.ad_lower x (one y)
    rwa [stop,map_sub,Submodule.mem_bot,sub_eq_zero] at h
  have b : e.ad x y ∈ series C 1 := (intrinsic C).lower x (p := 0) Submodule.mem_top
  have t := P.mem 2 (e.ad x y)
  rw [stop,Submodule.mem_bot] at t
  rw [red,ExpChart.ad_skew P.smooth,red,← ExpChart.ad_skew P.smooth,
    P.ad_symbol (i := 0) (j := 0) Submodule.mem_top Submodule.mem_top,
    P.pr_apply,P.fix b,t,sub_zero]

theorem class_two_lifts (stop : series C 2 = ⊥) (halt : series D 2 = ⊥) : Lifts Φ := by
  have h (x y : L) : Φ.map (e.ad x y) = d.ad (Φ.map x) (Φ.map y) := by
    rw [← two_ad P stop,← two_ad Q halt,graded_bracket]
  exact ⟨Φ.map,h,lift_symbols Φ Φ.map h Φ.first⟩

end QINilpotent.PaperI.Moving
