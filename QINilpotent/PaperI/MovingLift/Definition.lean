module

public import QINilpotent.PaperI.MovingComponent.Block

/-! A component block is liftable when a filtered isomorphism induces it in the chosen coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)


variable {P Q} (Φ : Identification P Q)

def Liftable (A : Module.End ℝ (letters Q)) : Prop :=
  ∃ F : L ≃ₗ[ℝ] M, (∀ x y, F (e.ad x y) = d.ad (F x) (F y)) ∧
    ∀ x, projection Q (F x) = A (reading Φ x)

omit [FiniteDimensional ℝ M] in
theorem projection_onto (Q : Split D) : Function.Surjective (projection Q) := by
  intro u
  obtain ⟨x,hx⟩ := Q.project_surj 0 ((pack Q).symm u)
  exact ⟨x,(congrArg (pack Q) hx).trans ((pack Q).apply_symm_apply u)⟩

theorem Liftable.bijective {Φ : Identification P Q} {A : Module.End ℝ (letters Q)}
    (h : Liftable Φ A) : Function.Bijective A := by
  obtain ⟨F,_,e⟩ := h
  have hs : Function.Surjective A := by
    intro x
    obtain ⟨y,hy⟩ := projection_onto Q x
    obtain ⟨z,rfl⟩ := F.surjective y
    exact ⟨reading Φ z,(e z).symm.trans hy⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩

end QINilpotent.PaperI.Moving
