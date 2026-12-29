module

public import QINilpotent.PaperI.BallCoordinates.Coordinates

/-! Bounded lower coordinates give a uniform bound on the next product correction. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]
variable {B : Set G}

theorem cross_bound (i : ℕ) (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ (i = 0 → K = 0) ∧
    ∀ n : ℕ, ∀ x y : L, ‖P.head i x‖ ≤ R → ‖P.head i y‖ ≤ R →
      ‖P.cross i (dy n) (P.head i x) (P.head i y)‖ ≤ K := by
  by_cases hi : i = 0
  · subst i
    refine ⟨0,le_rfl,fun _ => rfl,fun n x y _ _ => ?_⟩
    rw [← P.sum_lt,← P.sum_lt,Finset.range_zero,Finset.sum_empty,Finset.sum_empty,
      P.diagonal,norm_zero]
  let S := Metric.closedBall (0 : L) R
  have t := PolynomialMap.linear (LinearMap.fst ℝ ℝ (L × L))
  have a := PolynomialMap.linear (LinearMap.snd ℝ ℝ (L × L))
  have cont : Continuous (fun z : ℝ × L × L => P.cross i z.1 z.2.1 z.2.2) :=
    (P.poly_cross i t (a.map (LinearMap.fst ℝ L L)) (a.map (LinearMap.snd ℝ L L))).continuous
  have hc : IsCompact (Icc (0:ℝ) 1 ×ˢ (S ×ˢ S)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max K 0,le_max_right _ _,fun h => (hi h).elim,fun n x y hx hy => ?_⟩
  have hn : dy n ≤ 1 := by rw [dy_eq]; exact pow_le_one₀ (by norm_num) (by norm_num)
  apply le_max_of_le_left
  apply hK (dy n,P.head i x,P.head i y)
  exact ⟨⟨(dy_pos n).le,hn⟩,by simpa [S] using hx,by simpa [S] using hy⟩

theorem initial_bound (i : ℕ) (hb : IsCompact B) : ∃ R : ℝ,
    ∀ g ∈ B, ‖P.pr i (P.normal 0 g)‖ ≤ R :=
  hb.exists_bound_of_continuousOn
    ((P.pr i).continuous_of_finiteDimensional.comp (P.normal_cont 0)).continuousOn

end Split

end QINilpotent.PaperI.Scaling
