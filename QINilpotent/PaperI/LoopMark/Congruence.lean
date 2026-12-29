module

public import QINilpotent.PaperI.LoopMark.Graph
public import QINilpotent.PaperI.HessianLog.Actual

/-! Only the class of a marking modulo the third lower central subalgebra enters the first two comparison coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G L H M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m) {c : ℕ} (C : CentralFiltration e c)
    {b : L →ₗ[ℝ] M} {U : Type*} [AddCommGroup U] [Module ℝ U]

theorem compare_second :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (p : Dual ℝ M),
      (∀ a ∈ fourth I, p a = 0) →
      ∀ a ∈ I, ∀ b ∈ I, ∀ u ∈ I, a - u ∈ third I → ∀ x : U,
        secondRow V p x (comparison d (V.s.comp V.p) a b) =
          secondRow V p x (comparison d (V.s.comp V.p) u b) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p kill a ha b hb u hu he x
  have layer := pairing_layers D I V p kill x
  have h₁ := V.kill _ (third_le _ he)
  have h₂ := secondRow_kill V p kill x he
  rw [map_sub,sub_eq_zero] at h₁ h₂
  rw [comparison_second D layer V.mem V.inv ha hb,comparison_second D layer V.mem V.inv hu hb,
    map_sub V.p,map_sub V.p,h₁,h₂]

include C in
theorem marked_pair :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (A : SecondMark e I b) (x y : L),
      A.ref (e.product (x,y)) - d.product (A.ref x,A.ref y) ∈ third I := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I A x y
  exact marked_product D C I A x y _ _ (by rw [sub_self]; exact (third I).zero_mem)
    (by rw [sub_self]; exact (third I).zero_mem)

include C in
theorem marked_first :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (A : SecondMark e I b) (V : Piece I (second I) U) (x y : L),
      V.p (A.ref (e.product (x,y))) = V.p (d.product (A.ref x,A.ref y)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I A V x y
  have he := V.kill _ (third_le _ (marked_pair D C I A x y))
  rwa [map_sub,sub_eq_zero] at he

end QINilpotent.PaperI.Loops
