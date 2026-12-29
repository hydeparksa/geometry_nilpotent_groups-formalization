module

public import QINilpotent.PaperI.CutPrimitive.Cocycle

/-! Solving one twisted difference and excluding fixed vectors on a central summand. -/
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

theorem left_inv (ρ : G →* Module.End ℝ V) (g : G) (v : V) :
    ρ g⁻¹ (ρ g v) = v := by
  change (ρ g⁻¹ * ρ g) v = v
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

theorem right_inv (ρ : G →* Module.End ℝ V) (g : G) (v : V) :
    ρ g (ρ g⁻¹ v) = v := by
  simpa only [inv_inv] using left_inv ρ g⁻¹ v

theorem difference (h : Block M z) (hu : Unipotent ρ) (b : V →ₗ[ℝ] E)
    (hb : ∀ v, b v ∈ M.W) :
    ∃ p : V →ₗ[ℝ] E, (∀ v, p v ∈ M.W) ∧ δ S ρ p z = b := by
  obtain ⟨q,hq⟩ := solve h.unit (hu z) ((b.codRestrict M.W hb).comp (ρ z))
  let p := M.W.subtype.comp q
  refine ⟨p,fun v => (q v).property,?_⟩
  ext v
  have he := congrArg Subtype.val (hq (ρ z⁻¹ v))
  change S.T z (p (ρ z⁻¹ v)) - p (ρ z⁻¹ v) =
    b (ρ z (ρ z⁻¹ v)) + p (ρ z (ρ z⁻¹ v) - ρ z⁻¹ v) at he
  rw [right_inv,map_sub,← add_sub_assoc,sub_left_inj] at he
  change S.T z (p (ρ z⁻¹ v)) - p v = b v
  rw [he,add_sub_cancel_right]

theorem fixed_zero (h : Block M z) (hu : Unipotent ρ) {g : G}
    (hg : ∀ x ∈ M.W, S.T g x = S.T z x)
    (p : V →ₗ[ℝ] E) (hp : ∀ v, p v ∈ M.W) (he : tr S ρ g p = p) : p = 0 := by
  let q := p.codRestrict M.W hp
  have ha (v : V) : (M.T z - 1) (q v) = q ((ρ g - 1) v) := by
    have hh := DFunLike.congr_fun he (ρ g v)
    rw [apply,left_inv,hg _ (hp v)] at hh
    apply Subtype.ext
    change S.T z (p v) - p v = p (ρ g v - v)
    rw [hh,map_sub]
  exact LinearMap.ext fun v => congrArg Subtype.val (unique h.unit (hu g) q ha v)

end Twist

end QINilpotent.PaperI.Cuts
