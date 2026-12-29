module

public import QINilpotent.PaperI.IntrinsicTriple.Propagation

/-! The stable triple forces the second stage into the common kernel and kills two adjacent slow inputs. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {F : Submodule ℝ U → Submodule ℝ U} {β : U →ₗ[ℝ] U →ₗ[ℝ] W}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {m : U →ₗ[ℝ] W →ₗ[ℝ] Z} {E K : Submodule ℝ U}
    (read : Reads t β m E) (h : StableBracket F β K)

theorem Reads.mono {A : Submodule ℝ U} (read : Reads t β m E) (le : A ≤ E) :
    Reads t β m A := fun _ hx => read _ (le hx)

include h

theorem Reads.slow (all : Reads t β m ⊤)
    (zero : Vanishes t (stable F) (stable F) (stable F)) :
    chain F 2 ≤ t.common ∧ Vanishes t ⊤ (chain F 1) (chain F 1) := by
  have he := ((all.mono le_top).propagate h.top zero).2
  have hv := all.pair_zero h.second_top.le he
  refine ⟨?_,all.pair_zero h.square.le he⟩
  intro z hz
  apply t.mem_common.mpr
  intro x y
  rw [t.skew,hv x mem_top z hz y mem_top,neg_zero]

omit h in
theorem slow_third {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
    (P : Piece (third N) (fourth N) Z) (stableB : StableBracket F (beta V T) K)
    (zero : Vanishes (tensor V P.p) (stable F) (stable F) (stable F)) :
    chain F 2 ≤ (tensor V P.p).common ∧
      Vanishes (tensor V P.p) ⊤ (chain F 1) (chain F 1) := by
  exact Reads.slow stableB (reads_third V T P) zero

end QINilpotent.PaperI.Detection
