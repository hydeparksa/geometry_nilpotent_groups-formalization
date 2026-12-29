module

public import QINilpotent.PaperI.IntrinsicTriple.Extend

/-! The two reductions to vanishing of the descended trilinear map in the detection theorem. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W) (q : H →ₗ[ℝ] Z)
variable {D : Type*} [AddCommGroup D] [Module ℝ D]
    (P : Piece (third N) (fourth N) Z) (Q : Piece (fourth N) (fifth N) D)
    {E : Submodule ℝ U}
variable {D' : Type*} [AddCommGroup D'] [Module ℝ D']
    {F : Submodule ℝ U → Submodule ℝ U} (p : U →ₗ[ℝ] D')
    (h : StableBracket F (beta V T) (LinearMap.ker p))

include h

theorem third_reduction :
    (induced (tensor V P.p) (stable F) p).T = 0 ↔
      Vanishes (tensor V P.p) (stable F) (stable F) (stable F) :=
  (reads_third V T P).induced_zero p h.invisible

theorem fourth_reduction (common : stable F ≤ (tensor V P.p).common) :
    (induced (tensor V Q.p) (stable F) p).T = 0 ↔
      Vanishes (tensor V Q.p) (stable F) ⊤ (stable F) ∧
      Vanishes (tensor V Q.p) ⊤ (stable F) (stable F) := by
  have read := reads_fourth V T P Q common
  rw [read.induced_zero p h.invisible]
  exact ⟨read.propagate h.top,fun he x hx y _ z hz => he.1 x hx y mem_top z hz⟩

end QINilpotent.PaperI.Detection
