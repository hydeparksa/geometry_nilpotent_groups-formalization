module

public import QINilpotent.PaperI.Minimality.Theorem

/-! The second-order increment law after passing to a quotient by smaller powers. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open scoped commutatorElement
open Subgroup

variable {Γ E : Type*} [Group Γ] [AddCommGroup E] [Module ℝ E]
    {T : Γ →* Module.End ℝ E} {K : Γ → E} {P : Γ → Γ → E} {x y : Γ}

structure TwoLetters (T : Γ →* Module.End ℝ E) (K : Γ → E) (P : Γ → Γ → E)
    (x y : Γ) : Prop where
  fixed : ∀ s v, T s (T s v - v) = T s v - v → T s v = v
  second : ∀ g h, K (g*h) = K g + T g (K h) + P g h
  left : ∀ g h k, P (g*h) k = P g k + T g (P h k)
  right : ∀ g h k, P g (h*k) = P g h + P g k
  small : ∀ s, s = x ∨ s = y → K s = 0 ∧ P s s = 0

namespace TwoLetters
variable (h : TwoLetters T K P x y)

def nullRight (P : Γ → Γ → E) (z : Γ) := ∀ g, P g z = 0

def joint (T : Γ →* Module.End ℝ E) (x y : Γ) (v : E) := ∀ s, s = x ∨ s = y → T s v = v

def preserves (T : Γ →* Module.End ℝ E) (x y z : Γ) :=
  ∀ v, joint T x y v → T z v = v

def turn (s z : Γ) := s⁻¹ * z⁻¹ * s * z

theorem swap (s z : Γ) : s*z = z*s*turn s z := by unfold turn; group

include h in
theorem turn_null (s z : Γ) : nullRight P (turn s z) := by
  intro g
  have he := congrArg (P g) (swap s z)
  rw [h.right,h.right g (z*s),h.right g z,add_comm (P g z),left_eq_add] at he
  exact he

include h in
theorem unit : K 1 = 0 ∧ ∀ s, P 1 s = 0 := by
  have hk (s) := h.left 1 1 s
  have hp (s) : P 1 s = 0 := by
    simpa only [one_mul,map_one,one_apply_eq_self,left_eq_add] using hk s
  have he := h.second 1 1
  rw [one_mul,map_one,one_apply_eq_self,hp,add_zero,left_eq_add] at he
  exact ⟨he,hp⟩

end TwoLetters

end QINilpotent.PaperI.Scaling
