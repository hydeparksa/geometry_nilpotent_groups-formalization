module

public import QINilpotent.PaperI.StableBracket.Theorem
public import QINilpotent.Common.RemoveCommon
public import QINilpotent.Common.LieTriple

/-! The third and fourth components are evaluations of the actual triple on fixed lifts. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W) (q : H →ₗ[ℝ] Z)

abbrev fourth (N : LieIdeal ℝ H) := ⁅N,third N⁆
abbrev fifth (N : LieIdeal ℝ H) := ⁅N,fourth N⁆

theorem fourth_le (N : LieIdeal ℝ H) : fourth N ≤ third N := LieSubmodule.lie_le_right _ _
theorem fifth_le (N : LieIdeal ℝ H) : fifth N ≤ fourth N := LieSubmodule.lie_le_right _ _

noncomputable def tensor : Triple U Z where
  T := {
    toFun := fun x => ((lieTriple V.s).T x).compr₂ q
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      apply LinearMap.ext
      intro w
      simp
    map_smul' := by
      intro r x
      apply LinearMap.ext
      intro z
      apply LinearMap.ext
      intro w
      simp }
  skew := by
    intro x y z
    change q ((lieTriple V.s).T x y z) = -q ((lieTriple V.s).T x z y)
    rw [Triple.skew,map_neg]
  cyclic := by
    intro x y z
    have h := congrArg q ((lieTriple V.s).cyclic x y z)
    rw [map_add,map_add,map_zero] at h
    exact h

theorem tensor_apply (x y z : U) :
    (tensor V q).T x y z = q ⁅V.s x,⁅V.s y,V.s z⁆⁆ := rfl

noncomputable def pairing : U →ₗ[ℝ] W →ₗ[ℝ] Z :=
  (((bracket H).comp V.s).compl₂ T.s).compr₂ q

theorem pairing_apply (x : U) (w : W) : pairing V T q x w = q ⁅V.s x,T.s w⁆ := rfl

end QINilpotent.PaperI.Detection
