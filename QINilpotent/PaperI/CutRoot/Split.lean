module

public import QINilpotent.PaperI.CutRoot.Absolute

/-! The non-negative and negative parts of a symmetric quadratic form. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
namespace Root
variable {A : E →L[ℝ] E}

theorem split_unit (h : ‖A‖ ≤ 1) (hs : IsSelfAdjoint A) :
    ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧
      (∀ U, Commute U A → ∀ x ∈ M, U x ∈ M) ∧
      (∀ x ∈ M, 0 ≤ ⟪x,A x⟫) ∧ ∀ x ∈ Mᗮ, ⟪x,A x⟫ ≤ 0 := by
  obtain ⟨B,hb,hp,hc,he⟩ := unit_abs h hs
  have hc' : A * B = B * A := (hc A (Commute.refl _)).eq
  let M := LinearMap.ker (B-A).toLinearMap
  have hm (x : E) : x ∈ M ↔ B x = A x := sub_eq_zero
  refine ⟨M, (B-A).isClosed_ker, ?_, ?_, ?_⟩
  · intro U hu x hx
    apply (hm _).2
    exact (DFunLike.congr_fun (hc U hu).eq x).symm.trans <|
      (congrArg U ((hm x).1 hx)).trans (DFunLike.congr_fun hu.eq x)
  · intro x hx
    rw [← (hm x).1 hx]
    exact hp x
  · intro x hx
    have hh : (B-A)*(B+A) = 0 := by
      rw [sub_mul, mul_add, mul_add, he, hc']
      abel
    have hi (y : E) : (B + A) y ∈ M := DFunLike.congr_fun hh y
    have hz : (B+A) x = 0 := by
      have hk := (M.mem_orthogonal x).mp hx _ (hi ((B + A) x))
      exact inner_self_eq_zero.mp (((hb.add hs).isSymmetric _ _).symm.trans hk)
    have h' : B x = - A x := eq_neg_of_add_eq_zero_left hz
    simpa [h', inner_neg_right] using hp x

theorem split (hs : IsSelfAdjoint A) :
    ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧
      (∀ U, Commute U A → ∀ x ∈ M, U x ∈ M) ∧
      (∀ x ∈ M, 0 ≤ ⟪x,A x⟫) ∧ ∀ x ∈ Mᗮ, ⟪x,A x⟫ ≤ 0 := by
  let r := (1 + ‖A‖)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hl : ‖r • A‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, show r = (1 + ‖A‖)⁻¹ from rfl, inv_mul_le_iff₀ (by positivity)]
    simp
  obtain ⟨M,hM,hu,hp,hn⟩ := split_unit hl (IsSelfAdjoint.smul (star_trivial r) hs)
  refine ⟨M, hM, fun U h => hu U (h.smul_right r), ?_, ?_⟩
  · intro x hx
    have := hp x hx
    change 0 ≤ ⟪x,r • A x⟫ at this
    rw [real_inner_smul_right] at this
    exact nonneg_of_mul_nonneg_right this hr
  · intro x hx
    have := hn x hx
    change ⟪x,r • A x⟫ ≤ 0 at this
    rw [real_inner_smul_right] at this
    exact nonpos_of_mul_nonpos_right this hr

end Root

end QINilpotent.PaperI.Cuts
