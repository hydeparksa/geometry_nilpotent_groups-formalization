module

public import QINilpotent.PaperI.CutSpaces.Strong

/-! The Sylvester equation between an invertible difference and a nilpotent endomorphism. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [AddCommGroup V] [Module ℝ V]
namespace Twist
variable {L : E →L[ℝ] E} {N : Module.End ℝ V}

theorem unique (hL : IsUnit L) (hn : IsNilpotent N)
    (p : V →ₗ[ℝ] E) (h : ∀ v, L (p v) = p (N v)) (v : V) : p v = 0 := by
  obtain ⟨n,hN⟩ := hn
  have he : ∀ m : ℕ, (N ^ m) v = 0 → p v = 0 := by
    intro m
    induction m generalizing v with
    | zero =>
      intro hv
      change v = 0 at hv
      rw [hv,map_zero]
    | succ m ih =>
      intro hv
      rw [pow_succ] at hv
      have hh := (h v).trans (ih (N v) hv)
      obtain ⟨u,hu⟩ := hL
      rw [← hu] at hh
      have hh' : (u⁻¹.val * u.val) (p v) = u⁻¹.val 0 := congrArg u⁻¹.val hh
      rw [Units.inv_mul, map_zero] at hh'
      exact hh'
  exact he n (by rw [hN]; rfl)

theorem solve (hL : IsUnit L) (hn : IsNilpotent N) (b : V →ₗ[ℝ] E) :
    ∃ p : V →ₗ[ℝ] E, ∀ v, L (p v) = b v + p (N v) := by
  obtain ⟨n,hN⟩ := hn
  have he : ∀ v, b ((N^n) v) = 0 := fun v => by rw [hN]; exact map_zero b
  clear hN
  induction n generalizing b with
  | zero =>
    exact ⟨0,fun v => by simpa using (show b v = 0 from he v).symm⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih (b.comp N) (fun v => by
      have hh := he v
      rw [pow_succ'] at hh
      exact hh)
    obtain ⟨u,hu⟩ := hL
    let p := u⁻¹.val.toLinearMap.comp (b + q)
    refine ⟨p,fun v => ?_⟩
    have hl : L (p v) = b v + q v := by
      rw [← hu]
      change (u.val * u⁻¹.val) _ = _
      rw [Units.mul_inv]
      rfl
    have hr : p (N v) = q v := by
      have hh : b (N v) + q (N v) = u.val (q v) := (hq v).symm.trans (by rw [hu])
      change u⁻¹.val (b (N v) + q (N v)) = _
      rw [hh]
      change (u⁻¹.val * u.val) _ = _
      rw [Units.inv_mul]
      rfl
    rw [hl,hr]

end Twist

end QINilpotent.PaperI.Cuts
