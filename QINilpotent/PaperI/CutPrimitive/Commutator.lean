module

public import QINilpotent.PaperI.CutPrimitive.Difference

/-! Subtract the primitive at one element. Repeated commutation then kills the entire cocycle. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
namespace Twist
variable {S : Action G E} {ρ : G →* Module.End ℝ V}
variable {M : Space S} {z : G}

open Subgroup
open scoped commutatorElement

variable {c : G → V →ₗ[ℝ] E}

theorem vanishes (h : Block M z) (hu : Unipotent ρ) (hc : Cocycle S ρ c)
    (hm : ∀ g v, c g v ∈ M.W) (hz : c z = 0)
    (n : ℕ) {g : G} (hg : g ∈ upperCentralSeries G n) : c g = 0 := by
  induction n generalizing g with
  | zero =>
    rw [upperCentralSeries_zero, Subgroup.mem_bot] at hg
    rw [hg,hc.one]
  | succ n ih =>
    let k := ⁅g,z⁆
    have hk : c k = 0 := ih (mem_upperCentralSeries_succ_iff.mp hg z)
    have he : k*z = g*z*g⁻¹ := by unfold k; rw [commutatorElement_def,inv_mul_cancel_right]
    have ha : g*z = (k*z)*g := by rw [he,inv_mul_cancel_right]
    have hd := congrArg c ha
    rw [hc g z, hc (k*z) g, hc k z, hz, hk, map_zero, map_zero, add_zero, zero_add,
      zero_add] at hd
    refine fixed_zero h hu (g := k*z) ?_ (c g) (hm g) hd.symm
    intro x hx
    rw [he,S.mul,S.mul,h.central g _ (M.stable _ x hx),S.apply_inv]

theorem on_block [Group.IsNilpotent G] (h : Block M z) (hu : Unipotent ρ)
    (hc : Cocycle S ρ c) (hm : ∀ g v, c g v ∈ M.W) :
    ∃ p : V →ₗ[ℝ] E, (∀ v, p v ∈ M.W) ∧ ∀ g, δ S ρ p g = c g := by
  obtain ⟨p,hp,he⟩ := difference h hu (c z) (hm z)
  refine ⟨p,hp,fun g => ?_⟩
  have hh : ∀ g v, (c g - δ S ρ p g) v ∈ M.W := fun g v =>
    M.W.sub_mem (hm g v) (M.W.sub_mem (M.stable _ _ (hp _)) (hp v))
  exact (sub_eq_zero.mp <| vanishes h hu (hc.sub (exact_closed S ρ p)) hh
    (by simp only [he,sub_self]) (Group.nilpotencyClass G)
    (show g ∈ upperCentralSeries G _ by rw [upperCentralSeries_nilpotencyClass]; exact mem_top _)).symm

end Twist

end QINilpotent.PaperI.Cuts
