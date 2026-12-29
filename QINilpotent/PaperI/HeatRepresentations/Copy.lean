module

public import QINilpotent.PaperI.HeatRepresentations.Small

/-! Transport a Hilbert space to a chosen universe. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology
open scoped InnerProductSpace
open FreeAlgebra (lift lift_ι_apply)

namespace Unitary

universe w
variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (π : Unitary G E)

/-- A Hilbert space of small underlying cardinality may be replaced
by an isometrically isomorphic Hilbert space in the smaller universe. -/
theorem copy [CompleteSpace E] [Small.{w} E] :
    ∃ (F : Type w) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
      (_ : CompleteSpace F), Nonempty (E ≃ₗᵢ[ℂ] F) := by
  obtain ⟨F,⟨r⟩⟩ := (show Small.{w} E from inferInstance).equiv_small
  let e := r.symm
  let _ := e.addCommGroup
  let _ := e.addEquiv.module ℂ
  let L := e.addEquiv.linearEquiv ℂ
  let _ := NormedAddCommGroup.induced _ _ L L.injective
  let _ : InnerProductSpace ℂ F := InnerProductSpace.induced L
  let U : F ≃ₗᵢ[ℂ] E := { L with norm_map' := fun _ => rfl }
  exact ⟨_,_,_,U.toIsometryEquiv.completeSpace_iff.mpr inferInstance,⟨U.symm⟩⟩

end Unitary

end QINilpotent.PaperI.Estimates
