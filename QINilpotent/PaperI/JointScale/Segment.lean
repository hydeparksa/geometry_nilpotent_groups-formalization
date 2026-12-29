module

public import QINilpotent.PaperI.JointScale.Squares
public import QINilpotent.PaperI.ReturnWindow.Integral

/-! A signed flow segment is the sum of an endpoint difference and the primitive of the residual. Each gives a summable dyadic cost. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} {X : L} {u d : ℕ → Hilbert μ}
    (P : Spatial S) (strong : S.Strong) {M : ℝ}

include P strong

theorem primitive_line {x y : Hilbert μ} (h : HasLine e S X x y) (t : ℝ) :
    (Flow.line e P strong X).primitive t y = S.T (e.exp (t • X)) x - x := by
  have hd : S.HasD e X x y := h
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hd.line s) (((Flow.line e P strong X).continuous y).intervalIntegrable _ _)
  simpa only [zero_smul,e.zero,S.one] using! eq

variable [IsProbabilityMeasure μ] (h : ReturnWindow e S X 3 1 (α X) u d)
include h

theorem increment_bound (n : ℕ) (t : ℝ) (p : ℝ≥0∞) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    size p (Scalar.integral e S α (e.exp (t • X))) ≤
      size p (u n) + size p (u n) + |t| * size p (α X - d n) := by
  let F := Flow.line e P strong X
  rw [Scalar.line]
  change size p (F.primitive t (α X)) ≤ _
  have split := F.primitive_sub t (α X) (d n)
  rw [show F.primitive t (d n) = _ from primitive_line P strong (h.derivative n) t] at split
  rw [← sub_add_cancel (F.primitive t (α X)) (S.T (e.exp (t • X)) (u n)-u n),
    ← split,add_comm]
  have bu : Bound (fun q => size q (u n)) (u n) := ⟨h.all n,fun _ _ _ => le_rfl⟩
  have br : Bound (fun q => size q (α X - d n)) (α X - d n) :=
    ⟨(show All (α X) from h.velocity.all).sub (h.diff n),fun _ _ _ => le_rfl⟩
  exact (((F.bound t bu).sub bu).add (Returns.primitive_signed F t br)).le p hp ht

theorem ray_scale (hM : 0 ≤ M) :
    ∃ A, ScaleCost A ∧ ∀ n : ℕ, ∀ t : ℝ, |t| ≤ M * (2^n:ℝ)^3 →
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
        size p (Scalar.integral e S α (e.exp (t • X))) ≤ (2^n:ℝ) * A n p := by
  have a := cost_of_squares h.primitive
  have b := cost_of_squares h.residual
  refine ⟨_,(a.add a).add (b.scale hM),fun n t ht p hp he => ?_⟩
  refine (increment_bound P strong h n t p hp he).trans ?_
  simp only [size_smul,Real.rpow_one,show (3:ℝ) - 1 = (2:ℕ) by norm_num,
    Real.rpow_natCast,abs_of_pos (by positivity : 0 < (2^n:ℝ)⁻¹),
    abs_of_nonneg (sq_nonneg (2^n:ℝ))]
  rw [mul_add,mul_add,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right ht (positive _ _)).trans_eq (by ring))

end QINilpotent.PaperI.OneThird
