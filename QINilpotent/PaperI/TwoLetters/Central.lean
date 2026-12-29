module

public import QINilpotent.PaperI.TwoLetters.Second

/-! Induction along the upper central series fixes both coefficients on every commutator. -/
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

include h hz in
theorem upper (hn : nullRight P z) (n : ℕ) (hm : z ∈ upperCentralSeries Γ n) :
    joint T x y (K z) ∧ ∀ s, s = x ∨ s = y → joint T x y (P z s) := by
  induction n generalizing z with
  | zero =>
    rw [upperCentralSeries_zero,Subgroup.mem_bot] at hm
    subst z
    simp only [h.unit.1,h.unit.2,joint,map_zero,implies_true,and_self]
  | succ n ih =>
    have step (s : Γ) (hs : s = x ∨ s = y) :
        T s (K z) = K z ∧ joint T x y (P z s) := by
      obtain ⟨hk,hp⟩ := ih (turn_preserves hs hz) (h.turn_null s z) (turn_lower hm s)
      exact h.deep hs hz hn hk (hp s hs)
    exact ⟨fun s hs => (step s hs).1,fun s hs => (step s hs).2⟩

include h hz hs in
theorem comm [Group.IsNilpotent Γ] :
    joint T x y (K (turn s z)) ∧ joint T x y (P (turn s z) s) := by
  obtain ⟨n,hn⟩ := Group.IsNilpotent.nilpotent' (G := Γ)
  have he := h.upper (turn_preserves hs hz) (h.turn_null s z) n (by rw [hn]; exact Subgroup.mem_top _)
  exact ⟨he.1,he.2 s hs⟩

end TwoLetters

end QINilpotent.PaperI.Scaling
