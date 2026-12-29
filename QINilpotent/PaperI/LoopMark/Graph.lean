module

public import QINilpotent.PaperI.LoopMark.Basic

/-! The graph of the reduced marking is a subalgebra and hence a subgroup. -/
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

include C in
theorem marked_product :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (A : SecondMark e I b) (x y : L) (u v : M),
      A.ref x - u ∈ third I → A.ref y - v ∈ third I →
      A.ref (e.product (x,y)) - d.product (u,v) ∈ third I := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I A x y u v hx hy
  let C₀ := Geometry.Free.lengthen C (le_max_left c m)
  let D₀ := Geometry.Free.lengthen D (le_max_right c m)
  let R := A.ref.comp (LinearMap.fst ℝ L M) - LinearMap.snd ℝ L M
  let N := (third I).toSubmodule.comap R
  have he (z : L) (a : M) : (z,a) ∈ N ↔ (third I).mkQ (A.ref z) = (third I).mkQ a := by
    change A.ref z - a ∈ (third I).toSubmodule ↔ _
    rw [← Submodule.Quotient.mk_eq_zero]
    change (third I).mkQ (A.ref z - a) = 0 ↔ _
    rw [map_sub,sub_eq_zero]
  have closed : (C₀.pairChart D₀).closedUnder N := by
    rintro ⟨z,a⟩ hz ⟨w,t⟩ hw
    rw [C₀.pair_ad]
    change (e.ad z w,⁅a,t⁆) ∈ N
    rw [he,LieHom.map_lie,← (he _ _).mp hz,← (he _ _).mp hw,← LieHom.map_lie,← he]
    exact A.ad _ _
  exact (C₀.pair D₀).product_mem closed (x := (x,u)) (y := (y,v)) hx hy

end QINilpotent.PaperI.Loops
