module

public import QINilpotent.PaperI.CutTests.Regularise

/-! Separation by smooth test vectors for a strongly continuous action. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory Measure PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Action
variable [CompleteSpace E] [FiniteDimensional ℝ L]

theorem eq_zero (hS : S.Strong) (law : smoothLaw e) {x : E}
    (h : ∀ u, S.Smooth e u → ⟪x,u⟫ = 0) : x = 0 := by
  let _ := e.exp.t2Space
  let _ := e.exp.locallyCompactSpace_iff.mp inferInstance
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haar
  let f : C(G,ℝ) := ⟨fun g => ⟪x,S.T g x⟫, continuous_const.inner (hS x)⟩
  have he : regular μ e univ f = 0 := by
    ext φ
    rw [regular_apply,LinearMap.zero_apply,Complex.ofReal_eq_zero]
    exact (avg_inner μ hS φ x x).symm.trans (h _ (smooth_avg μ hS φ x law))
  have hz : f = 0 := regular_injective μ (e := e) (he.trans (map_zero _).symm)
  have he' : ⟪x,S.T 1 x⟫ = 0 := DFunLike.congr_fun hz 1
  rwa [S.one,inner_self_eq_zero] at he'

theorem separate (hS : S.Strong) (law : smoothLaw e) {x y : E}
    (h : ∀ u, S.Smooth e u → ⟪x,u⟫ = ⟪y,u⟫) : x = y := by
  apply sub_eq_zero.mp
  apply eq_zero hS law
  intro u hu
  rw [inner_sub_left,h u hu,sub_self]

end Action

end QINilpotent.PaperI.Cuts
