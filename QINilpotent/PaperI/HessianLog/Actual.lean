module

public import QINilpotent.PaperI.HessianLog.Moment
public import QINilpotent.PaperI.HessianLog.Layers

/-! Pointwise comparison laws on the ideal. No splitting of the second factor is required. -/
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

theorem rebase :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (p : Dual ℝ M),
      (∀ a ∈ fourth I, p a = 0) →
      ∀ a ∈ I, ∀ b ∈ I, ∀ Y ∈ I, ∀ Z ∈ I, ∀ x : U,
      let K := comparison d (V.s.comp V.p)
      secondRow V p x (K (d.product (a,Y)) (d.product (b,Z))) =
        secondRow V p x (K a b) + secondRow V p x (K Y Z) +
          (tensor V p).T x (delta V a b) (V.p Y + (1/2 : ℝ) • delta V Y Z) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p kill a ha b hb Y hY Z hZ x
  exact comparison_rebase D (pairing_layers D I V p kill x) V.mem V.inv ha hb hY hZ

theorem delta_product :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U),
      ∀ a ∈ I, ∀ b ∈ I, ∀ Y ∈ I, ∀ Z ∈ I,
      delta V (d.product (a,Y)) (d.product (b,Z)) = delta V a b + delta V Y Z := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V a ha b hb Y hY Z hZ
  exact delta_add D (pairing_layers D I V 0 (fun _ _ => rfl) 0) ha hb hY hZ

end QINilpotent.PaperI.Powers
