module

public import QINilpotent.PaperI.ConeIdentification.Metric

/-! The graded identification of §2 and its inverse are Lipschitz for the chosen distances. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m}
    (Q : Split D)

attribute [local instance] gradedMetric graded_left

structure Identification (P : Split C) (Q : Split D) where
  map : L ≃ₗ[ℝ] M
  prod : ∀ x y, map (P.prod 0 x y) = Q.prod 0 (map x) (map y)
  first : ∀ x, Q.pr 0 (map x) = map (P.pr 0 x)

namespace Identification
variable {P Q} (Φ : Identification P Q)

noncomputable def symm : Identification Q P where
  map := Φ.map.symm
  prod x y := by
    apply Φ.map.injective
    simp only [Φ.map.apply_symm_apply,Φ.prod]
  first x := by
    apply Φ.map.injective
    simp only [Φ.map.apply_symm_apply,← Φ.first]

noncomputable def hom : P.Point →* Q.Point where
  toFun x := Q.coord (Φ.map x.log)
  map_one' := congrArg Q.coord (map_zero Φ.map)
  map_mul' x y := congrArg Q.coord (Φ.prod x.log y.log)

noncomputable def block : P.Layer 0 →ₗ[ℝ] Q.Layer 0 :=
  (Q.project 0).comp (Φ.map.toLinearMap.comp (P.Layer 0).subtype)

theorem graded_hom :
    Flow.Graded Q.chart (Q.Layer 0).subtype P.chart (P.Layer 0).subtype Φ.hom Φ.block := by
  refine ⟨Q.coord.continuous.comp
    (Φ.map.continuous_of_finiteDimensional.comp P.coord.symm.continuous),fun v => ?_⟩
  change Q.coord (Φ.map v.val) = Q.coord (Q.pr 0 (Φ.map v.val))
  rw [Φ.first,P.fix_layer]

theorem lip : ∃ K : ℝ≥0, LipschitzWith K Φ.hom :=
  graded_lip (graded P).stratified (graded Q).stratified Φ.graded_hom

theorem inverse (x : Q.Point) : Φ.hom (Φ.symm.hom x) = x :=
  congrArg Q.coord (Φ.map.apply_symm_apply x.log)

end Identification

end QINilpotent.PaperI.Geometry
