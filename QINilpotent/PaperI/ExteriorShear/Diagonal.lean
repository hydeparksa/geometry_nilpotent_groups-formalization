module

public import QINilpotent.PaperI.KernelJoint.Theorem
public import QINilpotent.PaperI.CycleNormal.Shear

/-! The diagonal form on the marked space gives the lifted scalar normal
form used by the cycle argument. We keep the original first section. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Exterior
open Mark Detection Scaling Loops
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
    (kill : ∀ a ∈ fourth I, p a = 0)
    {n : ℕ} (A : Ordered.Diagonal (tensor V p) (Fin n))

noncomputable def lifted (kill : ∀ a ∈ fourth I, p a = 0) : Mark.Diagonal V p n where
  x := A.x
  y := A.p
  u := A.e
  dual := A.xe
  expand a ha b hb c hc := by
    have second : Powers.secondRow V p (V.p a) ⁅b,c⁆ = p ⁅a,⁅b,c⁆⁆ :=
      V.descend (p.comp ((bracket M).flip ⁅b,c⁆))
        (fun _ hx => kill _ (two_left hx (LieSubmodule.lie_mem_lie hb hc))) _ ha
    rw [← second,Powers.second_bracket V p kill _ hb hc,A.tensor]

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (B : L →ₗ[ℝ] M) (image : ∀ a v, V.act B a v ∈ (tensor V p).first)
include image

theorem regular_zero (j : Fin n) (a : L) (v : U) : A.x j (V.act B a v) = 0 :=
  (A.first _).mp (image _ _) j

include kill in
theorem lifted_zero (j : Fin n) (a : L) (v : U) :
    (lifted V p A kill).x j (V.act B a v) = 0 := regular_zero V p A B image j a v

end Exterior

end QINilpotent.PaperI
