module

public import QINilpotent.PaperII.AuditEuler.Fixed

/-! Restriction of the compact group action to the first graded component is continuous, even if it is zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Positive
open Module MeasureTheory Measure Filter Topology Set Forms Homology Euler Koszul Short.Exterior
open scoped RealInnerProductSpace

variable {L C : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [FiniteDimensional ℝ L] {B : L →ₗ[ℝ] Module.End ℝ L}
    {W : ℕ → Submodule ℝ L} [Group C] [TopologicalSpace C] {A : LinearAction C L}
    {n : ℕ}
    (h : Positive B W A)

noncomputable def firstAction : LinearAction C (W 0) where
  act := {
    toFun := fun g => (A.act g).restrict (h.grade g 0)
    map_one' := by
      apply ContinuousLinearMap.ext
      intro x
      exact Subtype.ext (DFunLike.congr_fun (map_one A.act) x.val)
    map_mul' := by
      intro g k
      apply ContinuousLinearMap.ext
      intro x
      exact Subtype.ext (DFunLike.congr_fun (map_mul A.act g k) x.val) }
  cont := by
    obtain ⟨p,d⟩ := (W 0).subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (W 0).subtype_injective)
    have c : Continuous (fun g => p.toContinuousLinearMap.comp ((A.act g).comp (W 0).subtypeL)) :=
      continuous_const.clm_comp (A.cont.clm_comp continuous_const)
    apply c.congr
    intro g
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.congr_fun d ⟨A.act g x.val,h.grade g 0 x x.property⟩

theorem first_value (g : C) (x : W 0) : (h.firstAction.act g x).val = A.act g x.val := rfl

omit [FiniteDimensional ℝ L] in
include h in
theorem alternating (x : L) : B x x = 0 := by
  have t := h.skew x x
  have z : (2:ℝ) • B x x = 0 := by rw [two_smul,add_eq_zero_iff_eq_neg]; exact t
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

end QINilpotent.PaperII.Audit.Positive
