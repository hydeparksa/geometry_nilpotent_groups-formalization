module

public import QINilpotent.PaperII.SevenMatrix.Matrix

/-! A commuting skew endomorphism kills the extra line and acts by a scalar on the highest line. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {A : End ℝ U} {K : W}
    (l : ∀ i, ⁅diag (lower i),K⁆ = 0) (r : ∀ i, ⁅diag (upper i),K⁆ = 0)

theorem lie_apply (J K : W) (v : S) :
    (⁅J,K⁆ : W).val v = J.val (K.val v) - K.val (J.val v) := rfl

theorem commute {h : Preserves A} (a : ⁅diag h,K⁆ = 0) (v : S) :
    (0,A (K.val v).2) = K.val (0,A v.2) := by
  apply sub_eq_zero.mp
  rw [← diag_apply h,← diag_apply h,← lie_apply,a]
  rfl

theorem vector {h : Preserves A} (a : ⁅diag h,K⁆ = 0) (v : S) (hv : A v.2 = 0) :
    A (K.val v).2 = 0 := by
  have t := commute a v
  rw [hv,show ((0,0) : S) = 0 from rfl,map_zero] at t
  exact congrArg Prod.snd t

theorem first_zero (K : W) : (K.val (1,0)).1 = 0 := by
  have t := skew K (1,0) (1,0)
  simp [wide_apply] at t
  linarith

include l r in
theorem line : K.val (1,0) = 0 := by
  apply Prod.ext (first_zero K)
  exact trivial (vector (r false) _ (map_zero _)) (vector (r true) _ (map_zero _))
    (vector (l false) _ (map_zero _))

include l r in
theorem highest_line : ∃ t : ℝ, K.val (0,top) = (0,t • top) := by
  obtain ⟨t,m⟩ := highest (vector (r false) (0,top) (killed _))
    (vector (r true) (0,top) (killed _))
  refine ⟨t,Prod.ext ?_ m⟩
  have h := skew K (0,top) (1,0)
  rw [line l r] at h
  simpa [wide_apply] using h

end QINilpotent.PaperII.Seven
