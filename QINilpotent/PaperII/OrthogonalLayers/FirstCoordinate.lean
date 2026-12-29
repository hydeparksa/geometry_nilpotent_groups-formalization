module

public import QINilpotent.PaperII.VectorModel.Layers
public import QINilpotent.PaperII.SerreQuotient.Lengths

/-! The ordinary simple roots and the first orthonormal weight coordinate. Only the possible first coordinates of a root are needed. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Serre PeriodicModel
open scoped RealInnerProductSpace

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : Datum ι} {o : ι} {i j : Node o} {q m : ℕ} {e : V} {α : Node o → V}

structure Coordinates (A : Datum ι) (o : ι) (α : Node o → V) (e : V) (q : ℕ) : Prop where
  unit : ‖e‖ = 1
  span : e ∈ Submodule.span ℝ (range α)
  independent : LinearIndependent ℝ α
  old : ∀ i j, 2 * ⟪α i,α j⟫ = ‖α i‖ ^ 2 * ((A.base o).entry i j : ℝ)
  first : ∀ i, ⟪α i,e⟫ = -1 ∨ ⟪α i,e⟫ = 0 ∨ ⟪α i,e⟫ = 1
  labels : ∀ i, 2 * ⟪α i,(q:ℝ) • e⟫ = ‖α i‖ ^ 2 * (A.bond i.val o : ℝ)

namespace Coordinates
variable (c : Coordinates A o α e q)
include c

theorem norm : ‖(q:ℝ) • e‖ ^ 2 = (q:ℝ)^2 := by
  rw [norm_smul,c.unit,mul_one,Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem unmarked (hq : 0 < q) (h : A.bond i.val o = 0) : ⟪α i,e⟫ = 0 := by
  have t := c.labels i
  rw [real_inner_smul_right,h,Nat.cast_zero,mul_zero,← mul_assoc] at t
  exact (mul_eq_zero.mp t).resolve_left (by positivity)

theorem marked (hq : 0 < q) : ∃ i : Node o, A.bond i.val o ≠ 0 := by
  by_contra! h
  have t (v : V) (g : v ∈ Submodule.span ℝ (range α)) : ⟪v,e⟫ = 0 := by
    induction g using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact c.unmarked hq (h i)
    | zero => rw [inner_zero_left]
    | add x y _ _ a b => rw [inner_add_left,a,b,add_zero]
    | smul a x _ b => rw [real_inner_smul_left,b,mul_zero]
  have z := t e c.span
  rw [real_inner_self_eq_norm_sq,c.unit,one_pow] at z
  exact one_ne_zero z

theorem marked_first (h : A.bond i.val o ≠ 0) : ⟪α i,e⟫ = 1 := by
  have t := c.labels i
  rw [real_inner_smul_right] at t
  have p := norm_pos_iff.mpr (c.independent.ne_zero i)
  have f : (0:ℝ) < A.bond i.val o := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have b : 0 < 2 * ((q:ℝ) * ⟪α i,e⟫) := by rw [t]; positivity
  rcases c.first i with a|a|a
  · rw [a,mul_neg_one] at b
    linarith [Nat.cast_nonneg (α := ℝ) q]
  · rw [a,mul_zero,mul_zero] at b
    exact (lt_irrefl _ b).elim
  exact a

end Coordinates

end QINilpotent.PaperII.OrthogonalModel
