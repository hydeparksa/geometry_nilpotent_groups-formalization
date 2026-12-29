module

public import QINilpotent.PaperI.TwoLetters.Turn

/-! A central-series step for the second increment. -/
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

include h hs hz

theorem second_swap (ht : joint T x y (K (turn s z))) :
    T s (K z) + P s z = K z + P z s + K (turn s z) := by
  have he := congrArg K (swap s z)
  rw [h.second s z,h.second (z*s),h.second z s,(h.small _ hs).1,map_zero,zero_add,add_zero,
    h.turn_null s z _,add_zero,map_mul,mul_apply_eq_comp,ht s hs,hz _ ht] at he
  exact he

theorem deep (hn : nullRight P z) (ht : joint T x y (K (turn s z)))
    (hp : joint T x y (P (turn s z) s)) :
    T s (K z) = K z ∧ joint T x y (P z s) := by
  have h₁ := h.first_swap hs hz hp
  have h₂ := h.second_swap hs hz ht
  rw [hn s,add_zero,add_assoc] at h₂
  have eq := sub_eq_iff_eq_add'.mpr h₂
  have hk : T s (K z) = K z := h.fixed s _ (by rw [eq,map_add,h₁,ht s hs])
  rw [hk,left_eq_add,add_eq_zero_iff_eq_neg] at h₂
  refine ⟨hk,fun t ht' => ?_⟩
  rw [h₂,map_neg,ht t ht']

end TwoLetters

end QINilpotent.PaperI.Scaling
