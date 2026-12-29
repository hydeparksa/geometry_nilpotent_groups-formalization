module

public import QINilpotent.PaperI.PathComparison.Top

/-! The stable approximation is adjusted to cover the prescribed ordinary first path. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    {V : Piece N (Mark.second N) U} (T : Piece (Mark.second N) (third N) W) {q : H →ₗ[ℝ] Z}
    {C : Submodule ℝ U}
    {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Bisection μ I} {x : I → Ω → H}
    {E : Submodule ℝ U} {s : I → Ω → E} {ε : ℝ}
variable {J : Type*} [AddCommGroup J] [Module ℝ J] (p : U →ₗ[ℝ] J)
    {f : I → Ω → J} (P : J →ₗ[ℝ] Image E p) (pr : ∀ a : Image E p, P a.val = a)

noncomputable def inward (E : Submodule ℝ U) : U →ₗ[ℝ] E :=
  (LinearMap.id - outside E).codRestrict E (inside E)

theorem inward_val (E : Submodule ℝ U) (v : U) : (inward E v).val = v - outside E v := rfl

theorem inward_fix (v : E) : inward E v.val = v := by
  apply Subtype.ext
  rw [inward_val,outside_kill v.property,sub_zero]

noncomputable def adjust (P : J →ₗ[ℝ] Image E p) (v : U) (b : J) : E :=
  inward E v + lift E p (P b - onto E p (inward E v))

theorem adjust_covers (v : U) (b : J) : onto E p (adjust p P v b) = P b := by
  rw [adjust,map_add,onto_lift,add_sub_cancel]

include pr

theorem adjust_formula (v : U) (b : J) : P b - onto E p (inward E v) =
    P ((b - p v) + p (outside E v)) := by
  rw [sub_add,← map_sub,← inward_val, map_sub P]
  exact congrArg (P b - ·) (pr (onto E p (inward E v))).symm

theorem adjust_error (v : U) (b : J) :
    v - (adjust p P v b).val =
      outside E v - (E.subtype.comp ((lift E p).comp P)) ((b - p v) + p (outside E v)) := by
  simp only [adjust,adjust_formula p P pr,Submodule.coe_add,LinearMap.comp_apply,
    Submodule.subtype_apply,inward_val]
  abel

end QINilpotent.PaperI.Detection
