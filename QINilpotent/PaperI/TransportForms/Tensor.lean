module

public import QINilpotent.PaperI.TransportForms.Action
public import QINilpotent.PaperI.IntrinsicTriple.Factor

/-! Invariance of the tensor induced by a row on the third layer. Only the values of the row on the fourth layer are assumed to vanish. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {L H : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [LieRing H] [LieAlgebra ℝ H]
    {N : LieIdeal ℝ H} (V : Piece N (second N) U) {q : Dual ℝ H} {A : L →ₗ[ℝ] H}

open LieSubmodule

structure Reading (N : LieIdeal ℝ H) (q : Dual ℝ H) (A : L →ₗ[ℝ] H) : Prop where
  kill : ∀ x ∈ fourth N, q x = 0
  invariant : ∀ a z, z ∈ third N → q ⁅A a,z⁆ = 0

namespace Reading

variable (h : Reading N q A)
include h

theorem project {x y z : H} (hx : x ∈ N) (hy : y ∈ N) (hz : z ∈ N) :
    (tensor V q).T (V.p x) (V.p y) (V.p z) = q ⁅x,⁅y,z⁆⁆ := by
  let W := Piece.standard (third_le N)
  have read := reads V W q (E := ⊤) fun i _ _ hi => h.kill _ (lie_mem_lie (V.mem i) hi)
  rw [read _ (show V.p x ∈ (⊤ : Submodule ℝ U) from Submodule.mem_top),
    beta_proj V W hy hz,pairing_apply]
  have hw := lie_mem_lie hy hz
  have hh := W.descend (q.comp (bracket H (V.s (V.p x))))
    (fun _ ha => h.kill _ (lie_mem_lie (V.mem _) ha)) _ hw
  exact hh.trans (V.descend (q.comp ((bracket H).flip ⁅y,z⁆))
    (fun _ ha => h.kill _ (two_left ha hw)) _ hx)

theorem compatible [LieModule.IsNilpotent H H] : Compatible (tensor V q) (V.act A) := by
  refine ⟨?_,FirstMap.products_zero V A⟩
  intro a x y z
  have e := h.invariant a _
    (lie_mem_lie (V.mem x) (lie_mem_lie (V.mem y) (V.mem z)))
  rw [leibniz_lie,leibniz_lie (A a) (V.s y),lie_add,map_add,map_add,← add_assoc] at e
  have b := h.project V (N.lie_mem (x := A a) (V.mem x)) (V.mem y) (V.mem z)
  have c := h.project V (V.mem x) (N.lie_mem (x := A a) (V.mem y)) (V.mem z)
  have d := h.project V (V.mem x) (V.mem y) (N.lie_mem (x := A a) (V.mem z))
  simp only [V.inv] at b c d
  rwa [V.act_apply,V.act_apply,V.act_apply,b,c,d]

end Reading

end QINilpotent.PaperI.Transport
