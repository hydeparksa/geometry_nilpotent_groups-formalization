module

public import QINilpotent.PaperI.CutPrimitive.Assemble

/-! A fixed field for a unipotent twist has invariant scalar coordinates. -/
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

theorem difference_fixed {g : G} {x : E}
    (h : S.T g (S.T g x - x) = S.T g x - x) : S.T g x = x := by
  let y := S.T g x - x
  have he : ⟪S.T g x,y⟫ = ⟪x,y⟫ := by
    have hh := S.iso g x y
    rw [show S.T g y = y from h] at hh
    exact hh
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪y,y⟫ = 0 by
    change ⟪S.T g x - x,y⟫ = 0
    rw [inner_sub_left,he,sub_self]))

theorem scalar_fixed (hu : Unipotent ρ) (p : V →ₗ[ℝ] E)
    (hp : ∀ g, tr S ρ g p = p) (v : V) : p v ∈ (Space.fixed S ⊤).W := by
  refine (Space.mem_fixed _ _).mpr fun g _ => ?_
  have hi (w : V) : p ((ρ g - 1) w) = S.T g (p w) - p w := by
    have he := DFunLike.congr_fun (hp g) (ρ g w)
    rw [apply,left_inv] at he
    change p (ρ g w - w) = _
    rw [map_sub,he]
  obtain ⟨n,hn⟩ := hu g
  have hv : ((ρ g - 1) ^ n) v = 0 := by rw [hn]; rfl
  clear hn
  induction n generalizing v with
  | zero =>
    change v = 0 at hv
    rw [hv,map_zero,map_zero]
  | succ n ih =>
    rw [pow_succ] at hv
    have hh := ih ((ρ g - 1) v) hv
    rw [hi] at hh
    exact difference_fixed hh

theorem primitive_unique (hu : Unipotent ρ) (hM : M.W ≤ (Space.fixed S ⊤).Wᗮ)
    (p q : V →ₗ[ℝ] E) (hp : ∀ v, p v ∈ M.W) (hq : ∀ v, q v ∈ M.W)
    (he : ∀ g, δ S ρ p g = δ S ρ q g) : p = q := by
  have hh (g : G) : tr S ρ g (p-q) = p-q := by
    have hk := he g
    unfold δ at hk
    rw [map_sub]
    calc
      _ = (tr S ρ g p - p) - (tr S ρ g q - q) + (p-q) := by abel
      _ = _ := by rw [hk, sub_self, zero_add]
  apply sub_eq_zero.mp
  ext v
  have hx := scalar_fixed hu (p-q) hh v
  exact inner_self_eq_zero.mp <| (Submodule.mem_orthogonal _ _).mp
    (hM (M.W.sub_mem (hp v) (hq v))) _ hx

end Twist

end QINilpotent.PaperI.Cuts
