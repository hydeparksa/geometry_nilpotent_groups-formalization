module

public import QINilpotent.PaperI.MovingLift.Relative
public import QINilpotent.PaperI.MovingLift.Definition

/-! A fixed isomorphism changes the moving target into the source. It can be restored after exponentiation on the observed quotient. -/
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

variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple (letters Q) Z} {f : Flag.Frame τ ι}
    {J A : Module.End ℝ (letters Q)} {U : (letters Q) ≃ₗ[ℝ] (letters Q)}
    (proj : Projects f J) (hu : Liftable Φ U.toLinearMap)

open Newton

include proj hu

theorem Liftable.relative (ha : Liftable Φ A)
    (r : Raises f (changeBy J U.symm.toLinearMap A)) :
    liftable e.ad (J.comp (reading Φ)) (changeBy J U.symm.toLinearMap A) := by
  obtain ⟨B,hB,b⟩ := hu
  obtain ⟨F,hF,a⟩ := ha
  have he (x : L) : reading Φ (B.symm (F x)) = U.symm (A (reading Φ x)) := by
    apply U.injective
    rw [U.apply_symm_apply,← a]
    exact (b _).symm.trans (congrArg (projection Q) (B.apply_symm_apply _))
  refine ⟨F.trans B.symm,fun x y => ?_,fun x => ?_⟩
  · apply B.injective
    rw [LinearEquiv.trans_apply,B.apply_symm_apply,hF,hB,LinearEquiv.trans_apply,
      LinearEquiv.trans_apply,B.apply_symm_apply,B.apply_symm_apply]
  · simp only [LinearMap.comp_apply,LinearEquiv.trans_apply,he,r.project proj,
      changeBy_apply,map_sub,LinearEquiv.coe_toLinearMap,add_sub_cancel]

theorem Liftable.restore (co : Consistent f J U.toLinearMap)
    (r : Raises f (changeBy J U.symm.toLinearMap 1))
    (h : liftable e.ad (J.comp (reading Φ)) (changeBy J U.symm.toLinearMap 1)) :
    ∃ B : L ≃ₗ[ℝ] M, (∀ x y, B (e.ad x y) = d.ad (B x) (B y)) ∧
      ∀ x, J (projection Q (B x)) = J (reading Φ x) := by
  obtain ⟨B,hB,b⟩ := hu
  obtain ⟨F,hF,a⟩ := h
  refine ⟨F.trans B,fun x y => ?_,fun x => ?_⟩
  · simp only [LinearEquiv.trans_apply,hF,hB]
  · have eq := a x
    simp only [LinearMap.comp_apply,r.project proj,changeBy_apply,one_apply_eq_self,
      map_sub,LinearEquiv.coe_toLinearMap,add_sub_cancel] at eq
    rw [LinearEquiv.trans_apply,b]
    exact (co.descends proj eq).trans (congrArg J (U.apply_symm_apply _))

end QINilpotent.PaperI.Moving
