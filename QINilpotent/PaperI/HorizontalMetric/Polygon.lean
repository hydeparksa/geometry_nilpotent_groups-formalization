module

public import QINilpotent.PaperII.Carnot.Generation
public import QINilpotent.PaperI.IntrinsicTriple.Reduction

/-! The length of a finite path of horizontal segments and its behaviour under translations and reversal. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    {x y : G} {r s : ℝ}

inductive Polygon (e : ExpChart G L) (i : V →ₗ[ℝ] L) : G → ℝ → Prop
  | start : Polygon e i 1 0
  | step {x : G} {r : ℝ} : Polygon e i x r → (v : V) → Polygon e i (x * e.exp (i v)) (r + ‖v‖)

namespace Polygon

theorem single (e : ExpChart G L) (i : V →ₗ[ℝ] L) (v : V) :
    Polygon e i (e.exp (i v)) ‖v‖ := by simpa using (start (e := e) (i := i)).step v

theorem nonneg (h : Polygon e i x r) : 0 ≤ r := by
  induction h with
  | start => exact le_rfl
  | step _ v ih => exact add_nonneg ih (norm_nonneg _)

theorem join (h : Polygon e i x r) (k : Polygon e i y s) : Polygon e i (x*y) (r+s) := by
  induction k with
  | start => simpa
  | step _ v ih => rw [← mul_assoc,← add_assoc]; exact ih.step v

theorem reverse (h : Polygon e i x r) : Polygon e i x⁻¹ r := by
  induction h with
  | start => rw [inv_one]; exact start
  | step _ v ih =>
    rw [mul_inv_rev,add_comm]
    simpa only [map_neg,e.neg,norm_neg] using (single e i (-v)).join ih

theorem scale (h : Polygon e i x r) (A : G ≃* G) (hs : 0 < s)
    (action : ∀ v, A (e.exp (i v)) = e.exp (i (s • v))) : Polygon e i (A x) (s*r) := by
  induction h with
  | start => rw [map_one,mul_zero]; exact start
  | step _ v ih =>
    rw [map_mul,action,mul_add]
    simpa only [norm_smul,Real.norm_of_nonneg hs.le] using ih.step (s • v)

end Polygon

end QINilpotent.PaperI.Geometry
