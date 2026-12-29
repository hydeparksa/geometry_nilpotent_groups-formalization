module

public import QINilpotent.PaperI.OrderedFrame.Block

/-! Paper I §13, eq:noone. To pass to the complexification it is
enough to know that every real projection of the proposed symmetric
matrix lies in the real image. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (F : Transport.Frame T ι)

variable (h : Reduced T)
include h

theorem noone (χ : Miss F → ℂ) (m : ℂ)
    (real : ∀ p : Dual ℝ ℂ, ∃ v, ∀ i j, block F v i j = p (χ j * χ i * m))
    (i : Miss F) : χ i * m = 0 := by
  by_contra hn
  have hc : χ i ≠ 0 := fun z => hn (by rw [z,zero_mul])
  have hd : χ i * χ i * m ≠ 0 := by
    rw [mul_assoc]
    exact mul_ne_zero hc hn
  have other (j : Miss F) (hj : j ≠ i) : χ j = 0 := by
    have e : χ j * χ i * m = 0 := by
      apply (forall_dual_apply_eq_zero_iff ℝ _).mp
      intro p
      obtain ⟨v,hv⟩ := real p
      rw [← hv]
      exact block_diagonal F h (fun a b => by rw [hv,hv,mul_comm (χ b)]) (Ne.symm hj)
    rw [mul_assoc] at e
    exact (mul_eq_zero.mp e).resolve_right hn
  let p := Complex.reLm.comp (LinearMap.mulRight ℝ (χ i * χ i * m)⁻¹)
  obtain ⟨v,hv⟩ := real p
  apply block_excludes F h i (v := v) (fun a b => by rw [hv,hv,mul_comm (χ b)])
  intro j
  rw [hv]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl]
    change Complex.re ((χ i * χ i * m) * (χ i * χ i * m)⁻¹) = 1
    rw [mul_inv_cancel₀ hd,Complex.one_re]
  simp [other j hj,hj]

end Ordered

end QINilpotent.PaperI
