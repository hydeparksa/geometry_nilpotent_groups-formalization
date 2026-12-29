module

public import QINilpotent.PaperI.ChoiceGraph.Independence

/-! The difference between two lifts of one prescribed intrinsic map is a central map from the abelianisation. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

variable {L H : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing H] [LieAlgebra ℝ H]
    {N : LieIdeal ℝ H} (hc : Central N) (B B' : L ≃ₗ⁅ℝ⁆ H)

theorem equal_on_generators [LieModule.IsNilpotent L L] (D : Submodule ℝ L)
    (gen : D ⊔ (layer L 1).toSubmodule = ⊤) (agree : ∀ a ∈ D, B a = B' a) : B = B' := by
  let R : LieSubalgebra ℝ L :=
    { toSubmodule := (B.toLinearEquiv.toLinearMap - B'.toLinearEquiv.toLinearMap).ker
      lie_mem' := by
        intro a b ha hb
        change B a - B' a = 0 at ha
        change B b - B' b = 0 at hb
        change B ⁅a,b⁆ - B' ⁅a,b⁆ = 0
        rw [B.map_lie,B'.map_lie,sub_eq_zero.mp ha,sub_eq_zero.mp hb,sub_self] }
  have le : D ≤ R.toSubmodule := fun a ha => sub_eq_zero.mpr (agree a ha)
  have he : ∀ a : L, a ∈ R := generate R fun a => (sup_le_sup_right le _)
    (show a ∈ D ⊔ (layer L 1).toSubmodule by rw [gen]; trivial)
  ext a
  exact sub_eq_zero.mp (he a)

abbrev Changes (L : Type*) [LieRing L] [LieAlgebra ℝ L] (N : LieIdeal ℝ H) :=
  (L ⧸ (layer L 1).toSubmodule) →ₗ[ℝ] (third N).toSubmodule

def Translates (t : Changes L N) : Prop :=
  ∀ x, B' x = B x + (t ((layer L 1).toSubmodule.mkQ x) : H)

include hc in
theorem unique_translation
    (same : ∀ x, (third N).mkQ (B' x) = (third N).mkQ (B x)) :
    ∃! t : Changes L N, Translates B B' t := by
  have mem (x : L) : B' x - B x ∈ third N := by
    apply (Submodule.Quotient.mk_eq_zero (third N).toSubmodule).mp
    change (third N).mkQ _ = 0
    rw [map_sub,same,sub_self]
  let r := (B'.toLinearEquiv.toLinearMap - B.toLinearEquiv.toLinearMap).codRestrict
    (third N).toSubmodule mem
  have e : (layer L 1).toSubmodule ≤ r.ker := by
    unfold layer
    rw [LieModule.lowerCentralSeries_succ,LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span',Submodule.span_le]
    rintro _ ⟨x,_,y,_,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    have a := hc (B' x) _ (mem y)
    have b := hc (B y) _ (mem x)
    change B' ⁅x,y⁆ - B ⁅x,y⁆ = 0
    rw [lie_sub,sub_eq_zero] at a b
    rw [B'.map_lie,B.map_lie,a,← lie_skew (B' x) (B y),b,lie_skew,sub_self]
  refine ⟨(layer L 1).toSubmodule.liftQ r e,fun x => ?_,fun t ht => ?_⟩
  · exact (add_sub_cancel _ _).symm
  apply LinearMap.ext
  intro u
  obtain ⟨x,rfl⟩ := (layer L 1).toSubmodule.mkQ_surjective u
  apply Subtype.ext
  change _ = B' x - B x
  rw [ht,add_sub_cancel_left]

end QINilpotent.PaperI.Choices
