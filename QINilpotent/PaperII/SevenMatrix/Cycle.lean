module

public import QINilpotent.PaperII.SevenMatrix.Columns
public import QINilpotent.PaperII.SevenMatrix.Separate

/-! The third power of the indicated inner derivation has eigenvalue minus sixty-four. This proves non-nilpotence without passing to a compact form. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra



theorem nonzero : T top ≠ 0 := by
  intro h
  have e := first (1,0)
  rw [h] at e
  have a : (0 : ℝ) = 1 - 2*0 := congrArg (fun x : S => x.2.1) e
  norm_num at a

theorem cycle : ⁅T centre,⁅T centre,⁅T centre,T top⁆⁆⁆ = (-64:ℝ) • T top := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (⁅T centre,⁅T centre,⁅T centre,T top⁆⁆⁆ : W).val x = (-64:ℝ) • (T top).val x
  simp only [lie_apply,first,zero_weight,Prod.fst_sub,Prod.snd_sub]
  ext <;> simp <;> ring

end QINilpotent.PaperII.Seven
