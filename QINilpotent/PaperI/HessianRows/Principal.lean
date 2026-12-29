module

public import QINilpotent.PaperI.HessianRows.Equations

/-! The third comparison equation, retaining the reference second marking in the affine term. -/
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

theorem tangent_third :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (p : Dual ℝ M),
      (∀ a ∈ fourth I, p a = 0) →
      ∀ K ∈ second I, ∀ f : U, ∀ Y ∈ I, ∀ Z ∈ I,
      p (tangent d K (V.s f) Y Z (V.s (delta V Y Z))) =
        principal V p (V.p Y) f K + weakTerm V p f Y Z := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p kill K hK f Y hY Z hZ
  let u := V.s (delta V Y Z)
  have he : V.p ((1/2 : ℝ) • Z - (1/6 : ℝ) • u) =
      (1/2 : ℝ) • V.p Y + (1/3 : ℝ) • delta V Y Z := by
    simp only [u,map_sub,map_smul,V.inv,delta]
    module
  have hc := nested V p kill f f
    (I.sub_mem (I.smul_mem (1/2 : ℝ) hZ) (I.smul_mem (1/6 : ℝ) (show u ∈ I from V.mem _)))
  rw [he,map_add,map_smul,map_smul] at hc
  change p (tangent d K (V.s f) Y Z (V.s (V.p (Z-Y)))) = _
  rw [tangent_expansion D I V p kill K hK _ (V.mem f) Y hY Z hZ,first_term V p kill hK hY]
  unfold u delta at hc
  rw [hc]
  simp only [principal,weakTerm,affineTerm,secondRow_apply,remainder,delta,smul_eq_mul]
  ring

end QINilpotent.PaperI.Powers
