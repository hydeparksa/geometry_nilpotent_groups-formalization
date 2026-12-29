module

public import QINilpotent.PaperI.CutRoot.Limit

/-! Taking the absolute value of a real symmetric operator. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
namespace Root
variable {A : E →L[ℝ] E}

theorem complement (h : ‖A‖ ≤ 1) (hs : IsSelfAdjoint A) :
    ‖1 - A * A‖ ≤ 1 := by
  have hc : ∀ x : E, ‖A x‖ ≤ ‖x‖ := fun x => (A.le_opNorm x).trans
    (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg x))
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖x - A (A x)‖ ≤ ‖x‖
  have he : ⟪x, A (A x)⟫ = ‖A x‖ ^ 2 :=
    (hs.isSymmetric x (A x)).symm.trans (real_inner_self_eq_norm_sq _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, he]
  nlinarith [hc (A x), norm_nonneg (A (A x))]

theorem unit_abs (h : ‖A‖ ≤ 1) (hs : IsSelfAdjoint A) :
    ∃ B : E →L[ℝ] E, IsSelfAdjoint B ∧ (∀ x, 0 ≤ ⟪x, B x⟫) ∧
      (∀ U, Commute U A → Commute U B) ∧ B * B = A * A := by
  obtain ⟨B,hb,hsb,hu,he⟩ := limit (complement h hs) (by
    show star _ = _
    rw [star_sub, star_one, star_mul, hs.star_eq])
  refine ⟨1 - B, (show IsSelfAdjoint (1 : E →L[ℝ] E) from star_one _).sub hsb, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ ⟪x, x - B x⟫
    rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_nonneg, sq]
    exact (le_abs_self _).trans <| (abs_real_inner_le_norm x (B x)).trans <|
      mul_le_mul_of_nonneg_left ((B.le_opNorm x).trans (by
        simpa using mul_le_mul_of_nonneg_right hb (norm_nonneg x))) (norm_nonneg x)
  · intro U hU
    exact (Commute.one_right U).sub_right
      (hu U ((Commute.one_right U).sub_right (hU.mul_right hU)))
  · rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul]
    rw [show 1 - B - (B - B * B) = 1 - (B+B) + B * B by abel, he]
    abel

end Root

end QINilpotent.PaperI.Cuts
