module

public import QINilpotent.PaperI.AmbiguityPair.Kernel
public import Mathlib.Algebra.Lie.Derivation.Basic

/-! The active kernel condition makes the two contractions of a difference symmetric. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U : Type*} [AddCommGroup U] [Module ℝ U] {V : Piece N (second N) U}
    {f : Dual ℝ H} {n : ℕ} (D : Diagonal V f n) (hc : Central N)
    {δ : H →ₗ[ℝ] H} (mem : ∀ x, δ x ∈ second N)
    (ker : ∀ (i : Fin n) (y : H), y ∈ N → D.x i (V.p y) = 0 → D.row i (δ y) = 0)

include ker in
theorem exchange (i : Fin n) {x y : H} (hx : x ∈ N) (hy : y ∈ N) :
    D.x i (V.p x) * D.row i (δ y) = D.x i (V.p y) * D.row i (δ x) := by
  let a := D.x i (V.p x)
  let b := D.x i (V.p y)
  have he := ker i (a • y - b • x) (N.sub_mem (N.smul_mem a hy) (N.smul_mem b hx))
    (by simp only [map_sub,map_smul,smul_eq_mul,a,b]; ring)
  simpa only [map_sub,map_smul,smul_eq_mul,sub_eq_zero,a,b] using he

include mem hc in
theorem expand (D : Diagonal V f n) {x : H} (hx : x ∈ N) (y : H) :
    f ⁅x,δ y⁆ = ∑ i, D.x i (V.p x) * D.row i (δ y) := by
  have he := hc.commute (V.diff x hx) (mem y)
  rw [sub_lie,sub_eq_zero] at he
  rw [← he]
  simpa only [LinearMap.comp_apply,bracket_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul] using D.row_relation (V.p x) (mem y)

include mem hc ker in
theorem symmetric {x y : H} (hx : x ∈ N) (hy : y ∈ N) :
    f ⁅x,δ y⁆ = f ⁅y,δ x⁆ := by
  rw [expand hc mem D hx,expand hc mem D hy]
  exact Finset.sum_congr rfl fun i _ => exchange D ker i hx hy

end QINilpotent.PaperI.Ambiguity
