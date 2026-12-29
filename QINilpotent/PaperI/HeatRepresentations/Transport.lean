module

public import QINilpotent.PaperI.HeatRepresentations.Copy

/-! Transport of irreducible unitary representations by a change of Hilbert space. -/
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
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (U : E ≃ₗᵢ[ℂ] F)

noncomputable def transport : Unitary G F where
  act g := (U.symm.trans (π.act g)).trans U
  one x := by simp only [LinearIsometryEquiv.trans_apply,π.one,U.apply_symm_apply]
  mul g h x := by
    simp only [LinearIsometryEquiv.trans_apply,π.mul,U.symm_apply_apply]
  continuous x := U.continuous.comp (π.continuous (U.symm x))

theorem transport_apply (g : G) (x : E) :
    (π.transport U).act g (U x) = U (π.act g x) := by
  change U (π.act g (U.symm (U x))) = _
  rw [U.symm_apply_apply]

theorem transport_nontrivial (n : π.NontrivialAction) :
    (π.transport U).NontrivialAction := by
  obtain ⟨g,x,h⟩ := n
  exact ⟨g,U x,by rw [π.transport_apply]; exact U.injective.ne h⟩

theorem transport_irreducible (h : π.Irreducible) : (π.transport U).Irreducible := by
  intro W cl stab
  let V := W.comap U.toLinearEquiv.toLinearMap
  have inv (g : G) (x : E) (hx : x ∈ V) : π.act g x ∈ V := by
    change U (π.act g x) ∈ W
    rw [← π.transport_apply U]
    exact stab g _ hx
  rcases h V (cl.preimage U.continuous) inv with e|e
  · left
    apply W.eq_bot_iff.mpr
    rintro y hy
    obtain ⟨x,rfl⟩ := U.surjective y
    rw [V.eq_bot_iff.mp e x hy,map_zero]
  · right
    apply top_unique
    rintro y _
    obtain ⟨x,rfl⟩ := U.surjective y
    exact show x ∈ V by rw [e]; exact Submodule.mem_top

end Unitary

end QINilpotent.PaperI.Estimates
