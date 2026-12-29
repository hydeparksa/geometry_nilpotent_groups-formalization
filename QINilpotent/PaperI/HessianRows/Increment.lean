module

public import QINilpotent.PaperI.HessianRows.Pairing
public import QINilpotent.PaperI.HessianRows.Principal

/-! The exact increment formula for the cubic error on a letter with zero first marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open LieSubmodule

variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
    (kill : ∀ a ∈ fourth I, p a = 0)

noncomputable def cubicError (f : U) (Y Z : M) : ℝ :=
  lower V p f Y Z + (tensor V p).T f f (delta V Y Z) / 3

noncomputable def primitiveTerm (T : Triple U ℝ) (c b : U) : ℝ :=
  T.T c c b / 3 + T.T b c b / 6

noncomputable def primitiveVelocity (T : Triple U ℝ) (c b v : U) : ℝ :=
  T.T c c v / 3 + (T.T v c b + T.T b c v) / 6

theorem primitive_identity (T : Triple U ℝ) (c b v : U) :
    T.T (c+b) (c+b) v / 3 - T.T b b v / 3 =
      primitiveVelocity T c b v + T.T c b ((1/2 : ℝ) • v) := by
  have he := T.cyclic v c b
  rw [T.skew b v c] at he
  simp only [primitiveVelocity,map_add,map_smul,LinearMap.add_apply,smul_eq_mul]
  linarith

theorem error_increment (c b : U) {Y Z : M} (hY : V.p Y = 0) :
    cubicError V p (c+b) Y Z - cubicError V p b Y Z =
      primitiveVelocity (tensor V p) c b (delta V Y Z) + kRhs V p c b Y Z := by
  have he := primitive_identity (tensor V p) c b (delta V Y Z)
  have hl : lower V p (c+b) Y Z = lower V p c Y Z + lower V p b Y Z := by
    simp only [lower,secondRow_apply,map_add,add_lie]
  rw [cubicError,cubicError,hl,kRhs,hY,zero_add]
  linarith

end QINilpotent.PaperI.Powers
