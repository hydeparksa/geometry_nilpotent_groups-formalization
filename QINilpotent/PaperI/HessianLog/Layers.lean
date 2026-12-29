module

public import QINilpotent.PaperI.HessianLog.First

/-! Bracketing against a fixed first direction defines a second-layer reading even without a section of the second layer. -/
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

omit [FiniteDimensional ℝ M] in
theorem pairing_layers :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (p : Dual ℝ M),
      (∀ a ∈ fourth I, p a = 0) →
      ∀ x : U, LayerPair d I.toSubmodule V.p (secondRow V p x) ((tensor V p).T x) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p kill x
  refine ⟨fun _ _ hz => I.lie_mem hz,?_,?_,(tensor V p).skew x⟩
  · rw [derived_eq D I]
    exact fun _ hz => V.kill _ hz
  · exact fun _ hy _ hz => second_bracket V p kill x hy hz

theorem comparison_mem :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U),
      ∀ a ∈ I, ∀ b ∈ I, comparison d (V.s.comp V.p) a b ∈ second I := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V a ha b hb
  obtain ⟨hm,hz⟩ := comparison_first D (pairing_layers D I V 0 (fun _ _ => rfl) 0) V.mem V.inv ha hb
  exact (V.zero _ hm).mp hz

end QINilpotent.PaperI.Powers
