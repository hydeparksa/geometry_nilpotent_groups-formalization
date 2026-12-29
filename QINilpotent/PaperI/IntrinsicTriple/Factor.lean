module

public import QINilpotent.PaperI.IntrinsicTriple.Weights

/-! The third component factors through the second bracket, and so does the fourth on suitable inputs. -/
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

open LieSubmodule

def Reads (t : Triple U Z) (β : U →ₗ[ℝ] U →ₗ[ℝ] W)
    (m : U →ₗ[ℝ] W →ₗ[ℝ] Z) (E : Submodule ℝ U) :=
  ∀ x ∈ E, ∀ y z, t.T x y z = m x (β y z)

theorem reads (h : ∀ x ∈ E, ∀ a ∈ third N, q ⁅V.s x,a⁆ = 0) :
    Reads (tensor V q) (beta V T) (pairing V T q) E := by
  intro x hx y z
  exact (T.descend (q.comp (bracket H (V.s x))) (h x hx) _
    (lie_mem_lie (V.mem y) (V.mem z))).symm

theorem reads_third :
    Reads (tensor V P.p) (beta V T) (pairing V T P.p) E :=
  reads V T P.p fun x _ _ ha => P.kill _ (lie_mem_lie (V.mem x) ha)

include T in
theorem third_proj {x y z : H} (hx : x ∈ N) (hy : y ∈ N) (hz : z ∈ N) :
    (tensor V P.p).T (V.p x) (V.p y) (V.p z) = P.p ⁅x,⁅y,z⁆⁆ := by
  rw [reads_third V T P (E := ⊤) _ (show V.p x ∈ (⊤ : Submodule ℝ U) from Submodule.mem_top),beta_proj V T hy hz,pairing_apply]
  have hw := lie_mem_lie hy hz
  have hh := T.descend (P.p.comp (bracket H (V.s (V.p x))))
    (fun _ ha => P.kill _ (lie_mem_lie (V.mem _) ha)) _ hw
  exact hh.trans (V.descend (P.p.comp ((bracket H).flip ⁅y,z⁆))
    (fun _ ha => P.kill _ (two_left ha hw)) _ hx)

end QINilpotent.PaperI.Detection
