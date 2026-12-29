module

public import QINilpotent.PaperI.CutRoot.Absolute

/-! A real spectral split which keeps the entire kernel on the nonnegative side. This fixes the convention at the angular threshold. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology Metric


namespace Threshold
open Cuts
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
namespace Frequency
variable {A : E →L[ℝ] E}

theorem split_closed (self : IsSelfAdjoint A) :
    ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧
      (∀ U, Commute U A → ∀ x ∈ M, U x ∈ M) ∧ (∀ x, A x = 0 → x ∈ M) ∧
      (∀ x ∈ M, 0 ≤ ⟪x,A x⟫) ∧ ∀ x ∈ Mᗮ, ⟪x,A x⟫ ≤ 0 := by
  let r := (1 + ‖A‖)⁻¹
  have pos : 0 < r := by unfold r; positivity
  let T := r • A
  have h : ‖T‖ ≤ 1 := by
    rw [show T = r • A from rfl,norm_smul,Real.norm_of_nonneg pos.le,
      show r = (1 + ‖A‖)⁻¹ from rfl,inv_mul_le_iff₀ (by positivity)]
    simp
  have hs : IsSelfAdjoint T := IsSelfAdjoint.smul (star_trivial r) self
  obtain ⟨B,hb,hp,hc,he⟩ := Root.unit_abs h hs
  have eq : T * B = B * T := (hc T (Commute.refl _)).eq
  let M := LinearMap.ker (B-T).toLinearMap
  have hm (x : E) : x ∈ M ↔ B x = T x := sub_eq_zero
  have scale (x : E) : ⟪x,T x⟫ = r * ⟪x,A x⟫ := real_inner_smul_right _ _ _
  refine ⟨M,(B-T).isClosed_ker,?_,?_,?_,?_⟩
  · intro U hu x hx
    have com : Commute U T := hu.smul_right r
    apply (hm _).2
    exact (DFunLike.congr_fun (hc U com).eq x).symm.trans <|
      (congrArg U ((hm x).1 hx)).trans (DFunLike.congr_fun com.eq x)
  · intro x hx
    have ht : T x = 0 := by change r • A x = _; rw [hx,smul_zero]
    rw [hm,ht]
    apply (show ⟪B x, B x⟫ = 0 ↔ B x = 0 from inner_self_eq_zero).mp
    have hz : B (B x) = T (T x) := DFunLike.congr_fun he x
    rw [show ⟪B x, B x⟫ = ⟪x,B (B x)⟫ from hb.isSymmetric x (B x),hz,ht,map_zero,inner_zero_right]
  · intro x hx
    have hh := hp x
    rw [(hm _).mp hx,scale] at hh
    exact nonneg_of_mul_nonneg_right hh pos
  intro x hx
  have hh : (B-T)*(B+T) = 0 := by
    rw [sub_mul,mul_add,mul_add,he,eq]
    abel
  have hi (y : E) : (B + T) y ∈ M := DFunLike.congr_fun hh y
  have hz : (B+T) x = 0 := by
    have hk := (M.mem_orthogonal x).mp hx _ (hi ((B + T) x))
    exact inner_self_eq_zero.mp (((hb.add hs).isSymmetric _ _).symm.trans hk)
  have h' : B x = - T x := eq_neg_of_add_eq_zero_left hz
  have k := hp x
  rw [h',inner_neg_right,scale] at k
  exact nonpos_of_mul_nonpos_right (neg_nonneg.mp k) pos

end Frequency

end Threshold

end QINilpotent.PaperI
