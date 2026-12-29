module

public import QINilpotent.PaperI.FreeThree.Extension
public import QINilpotent.PaperI.OrdinaryLayers.Ordinary

/-! The second reading is the ordinary second projection after
mapping the horizontal letters to their images in the target. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module Set
open PaperII Scaling
open scoped NNReal ENNReal Pointwise

namespace Model
variable {R M : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart R M} {m : ℕ} {Q : CentralFiltration d m}
    (X : Split Q) {U : Submodule ℝ (X.Layer 0)} {c : ℕ}
    (W : Model U c) (hm : m ≤ c)

noncomputable def pairReading : W.L →ₗ[ℝ] X.Layer 1 :=
  (X.project 1).comp (W.linear Q hm ((X.Layer 0).subtype.comp U.subtype)).toLinearMap

theorem pair_bracket (x y : U) :
    W.pairReading X hm (W.e.ad (W.i x) (W.i y)) = X.twoBracket x.val y.val := by
  rw [pairReading,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    W.linear_ad,W.linear_lift,W.linear_lift]
  rfl

end Model

end QINilpotent.PaperI.Geometry.Free
