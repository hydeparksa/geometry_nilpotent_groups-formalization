module

public import QINilpotent.PaperI.HessianRows.Equations

/-! Pairing the comparison with any fixed first direction gives the second equation. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open LieSubmodule

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)
    {U : Type*} [AddCommGroup U] [Module ℝ U]

theorem tangent_second :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (p : Dual ℝ M),
      (∀ a ∈ fourth I, p a = 0) →
      ∀ K ∈ second I, ∀ f : U, ∀ Y ∈ I, ∀ Z ∈ I,
      ∀ x : U, secondRow V p x (tangent d K (V.s f) Y Z (V.s (delta V Y Z))) =
        kRhs V p x f Y Z := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p kill K hK f Y hY Z hZ x
  let r := secondRow V p x
  have hr : ∀ a ∈ fourth I, r a = 0 :=
    fun a ha => secondRow_kill V p kill x (fourth_le I ha)
  have hK' : r ⁅K,Y⁆ = 0 := by
    rw [← lie_skew,map_neg,secondRow_kill V p kill x (lie_mem_lie hY hK),neg_zero]
  let u := V.s (delta V Y Z)
  have hu : u ∈ I := V.mem _
  have eq : V.p (Z - (1/2 : ℝ) • u) = V.p Y + (1/2 : ℝ) • delta V Y Z := by
    simp only [u,map_sub,map_smul,V.inv,delta]
    module
  have e := nested V p kill x f (I.sub_mem hZ (I.smul_mem (1/2 : ℝ) hu))
  rw [eq] at e
  have ee : r ⁅V.s f,⁅V.s f,(1/2 : ℝ) • Z - (1/6 : ℝ) • u⁆⁆ = 0 :=
    secondRow_kill V p kill x (lie_mem_lie (V.mem f)
      (lie_mem_lie (V.mem f) (I.sub_mem (I.smul_mem _ hZ) (I.smul_mem _ hu))))
  change r (tangent d K (V.s f) Y Z (V.s (V.p (Z-Y)))) = _
  unfold u delta at ee e
  rw [tangent_expansion D I V r hr K hK _ (V.mem f) Y hY Z hZ,hK',ee,zero_add,add_zero]
  exact congrArg (r (remainder V Y Z) + ·) e

end QINilpotent.PaperI.Powers
