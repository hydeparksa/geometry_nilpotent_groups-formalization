module

public import QINilpotent.PaperI.ChoiceCentre.Difference

/-! Conversely every central change of the horizontal generators gives a unique lift of the same intrinsic map. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

variable {L H : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing H] [LieAlgebra ℝ H]
    {N : LieIdeal ℝ H} (hc : Central N) (B B' : L ≃ₗ⁅ℝ⁆ H)

theorem translate_same {t : Changes L N} (h : Translates B B' t) (x : L) :
    (third N).mkQ (B' x) = (third N).mkQ (B x) := by
  rw [h x,map_add]
  exact add_eq_left.mpr ((Submodule.Quotient.mk_eq_zero (third N).toSubmodule).mpr (t _).property)

theorem bracket_mem (x y : L) : ⁅x,y⁆ ∈ layer L 1 := by
  unfold layer
  rw [LieModule.lowerCentralSeries_succ,LieModule.lowerCentralSeries_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ H] [FiniteDimensional ℝ L]
include hc

theorem translate (t : Changes L N) :
    ∃! C : L ≃ₗ⁅ℝ⁆ H, Translates B C t := by
  let r := t.comp (layer L 1).toSubmodule.mkQ
  let b := B.toLinearEquiv.toLinearMap + (third N).toSubmodule.subtype.comp r
  have br (x y : L) : b ⁅x,y⁆ = ⁅b x,b y⁆ := by
    have z : r ⁅x,y⁆ = 0 := by
      change t (Submodule.Quotient.mk _) = _
      rw [(Submodule.Quotient.mk_eq_zero (layer L 1).toSubmodule).mpr (bracket_mem x y),map_zero]
    change B ⁅x,y⁆ + (r ⁅x,y⁆ : H) = ⁅B x + (r x : H),B y + (r y : H)⁆
    rw [z,Submodule.coe_zero,add_zero,B.map_lie,lie_add,hc _ _ (r y).property,add_zero,
      add_lie,← lie_skew (r x : H) (B y),hc _ _ (r x).property,neg_zero,add_zero]
  let g : L →ₗ⁅ℝ⁆ H := { b with map_lie' := fun {x y} => br x y }
  have bij : Function.Bijective g := by
    apply marked_bijective g B.toLinearEquiv.finrank_eq
    intro w
    obtain ⟨x,rfl⟩ := B.surjective w
    refine ⟨x,?_⟩
    change B x - (B x + (r x : H)) ∈ _
    rw [sub_add_cancel_left]
    exact (layer H 1).neg_mem (second_derived N (third_le N (r x).property))
  refine ⟨LieEquiv.ofBijective g bij,fun _ => rfl,fun T ht => ?_⟩
  ext x
  exact ht x

end QINilpotent.PaperI.Choices
