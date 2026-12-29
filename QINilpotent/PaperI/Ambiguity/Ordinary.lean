module

public import QINilpotent.PaperI.Ambiguity.Theorem

/-! Equality of the ordinary second components alone suffices for containment in the third lower central term. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

open PaperII Detection Geometry Estimates Transfer Areas Measure Powers OneThird
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]

theorem ordinary_component :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (B B' : L ≃ₗ⁅ℝ⁆ M) (A : LieDerivation ℝ M M), Shear I B B' A →
      (∀ a, Q.project 1 (B a) = Q.project 1 (B' a)) →
      ∀ x, A x ∈ Mark.second I ⊓ layer M 2 := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I B B' A h same x
  refine ⟨h.image _,?_⟩
  change A x ∈ series D 2
  rw [Q.mem_iff]
  intro i hi
  rw [← Q.project_zero]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact kill_second (Q.project 0) Q.ordinary.kill I _ (h.image x)
  have he := same (B.symm x)
  rw [B.apply_symm_apply,h.formula,map_add] at he
  exact (add_left_cancel ((add_zero _).trans he)).symm

end QINilpotent.PaperI.Ambiguity
