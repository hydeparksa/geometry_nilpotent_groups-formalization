module

public import QINilpotent.PaperI.HessianVelocity.Expansion

/-! The second reading and its evaluation against a first marking. -/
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

noncomputable def secondRow (x : U) : Dual ℝ M := p.comp (bracket M (V.s x))

theorem secondRow_apply (x : U) (K : M) : secondRow V p x K = p ⁅V.s x,K⁆ := rfl

include kill

theorem secondRow_kill (x : U) {K : M} (hK : K ∈ third I) : secondRow V p x K = 0 :=
  kill _ (lie_mem_lie (V.mem x) hK)

theorem first_term {K Y : M} (hK : K ∈ second I) (hY : Y ∈ I) :
    p ⁅K,Y⁆ = -secondRow V p (V.p Y) K := by
  have he : secondRow V p (V.p Y) K = p ⁅Y,K⁆ :=
    V.descend (p.comp ((bracket M).flip K)) (fun _ hx => kill _ (two_left hx hK)) _ hY
  rw [he,← map_neg,lie_skew]

theorem nested (x y : U) {Z : M} (hZ : Z ∈ I) :
    p ⁅V.s x,⁅V.s y,Z⁆⁆ = (tensor V p).T x y (V.p Z) :=
  (V.descend ((secondRow V p x).comp (bracket M (V.s y)))
    (fun _ hz => secondRow_kill V p kill x (lie_mem_lie (V.mem y) hz)) _ hZ).symm

theorem second_bracket (x : U) {Y Z : M} (hY : Y ∈ I) (hZ : Z ∈ I) :
    secondRow V p x ⁅Y,Z⁆ = (tensor V p).T x (V.p Y) (V.p Z) := by
  have he : secondRow V p x ⁅V.s (V.p Y),Z⁆ = secondRow V p x ⁅Y,Z⁆ :=
    V.descend ((secondRow V p x).comp ((bracket M).flip Z))
      (fun _ hy => secondRow_kill V p kill x (by
        change ⁅_,Z⁆ ∈ third I
        rw [← lie_skew]
        exact (third I).neg_mem (lie_mem_lie hZ hy))) _ hY
  rw [← he,secondRow_apply,nested V p kill _ _ hZ]

end QINilpotent.PaperI.Powers
