module

public import QINilpotent.PaperI.TwoLetters.Law

/-! An interchange of letters differs by a commutator one step lower in the upper central series. -/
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

include hs in
theorem letter : preserves T x y s := fun _ hv => hv s hs

include hs hz in
theorem turn_preserves : preserves T x y (turn s z) := by
  intro v hv
  have inv (g : Γ) (hg : T g v = v) : T g⁻¹ v = v := by
    have hh := congrArg (T g⁻¹) hg
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at hh
    exact hh.symm
  have hs' := hv s hs
  have hz' := hz v hv
  simp only [turn,map_mul,mul_apply_eq_comp,hz',hs',inv _ hz',inv _ hs']

theorem turn_lower {n : ℕ} (h : z ∈ upperCentralSeries Γ (n+1)) (s : Γ) :
    turn s z ∈ upperCentralSeries Γ n := by
  have he := mem_upperCentralSeries_succ_iff.mp ((upperCentralSeries Γ (n+1)).inv_mem h) s⁻¹
  have hi := (upperCentralSeries Γ n).inv_mem he
  rw [commutatorElement_inv,commutatorElement_def,inv_inv,inv_inv] at hi
  exact hi

include h hs hz

theorem first_swap (ht : joint T x y (P (turn s z) s)) :
    T s (P z s) = P z s := by
  have he := congrArg (fun g => P g s) (swap s z)
  rw [h.left s z,h.left (z*s),h.left z s,(h.small _ hs).2,map_zero,zero_add,add_zero,
    map_mul,mul_apply_eq_comp,ht s hs,hz _ ht] at he
  apply h.fixed
  have hd : T s (P z s) - P z s = P (turn s z) s := sub_eq_iff_eq_add'.mpr he
  rw [hd,ht s hs]

end TwoLetters

end QINilpotent.PaperI.Scaling
