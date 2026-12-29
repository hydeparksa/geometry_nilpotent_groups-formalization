module

public import QINilpotent.PaperI.TwoLetters.Central

/-! The coefficient of either letter doubles when the other displacement doubles. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open scoped commutatorElement
open Subgroup

variable {Γ E : Type*} [Group Γ] [AddCommGroup E] [Module ℝ E]
    {T : Γ →* Module.End ℝ E} {K : Γ → E} {P : Γ → Γ → E} {x y : Γ}

namespace TwoLetters
variable (h : TwoLetters T K P x y) {s z : Γ}
    (hs : s = x ∨ s = y) (hz : preserves T x y z)

variable [Group.IsNilpotent Γ]

include h hs

theorem fixed_cross (hz : z = x ∨ z = y) : T s (P s z) = P s z := by
  obtain ⟨hk,hp⟩ := h.comm hs (letter hz)
  have he := h.second_swap hs (letter hz) hk
  rw [(h.small _ hz).1,map_zero,zero_add,zero_add] at he
  rw [he,map_add,h.first_swap hs (letter hz) hp,hk s hs]

theorem doubling (hz : z = x ∨ z = y) : P (s*s) z = (2 : ℝ) • P s z := by
  rw [h.left,h.fixed_cross hs hz,two_smul ℝ]

end TwoLetters

end QINilpotent.PaperI.Scaling
