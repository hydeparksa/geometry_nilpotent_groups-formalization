module

public import QINilpotent.PaperII.PowerSum.Horizontal
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! For a finite signed fibre the leading Hankel determinant
in its cardinality is nonzero if the values are distinct. All
larger determinants vanish even when the values coincide. -/
@[expose] public section
namespace QINilpotent.PaperII.Hankel
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct

variable {n d : ℕ} {a w : Fin n → ℂ} {m : ℕ → ℂ}

open Matrix

noncomputable def block (m : ℕ → ℂ) (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => m (i.val+j.val)

noncomputable def minor (m : ℕ → ℂ) (d : ℕ) := (block m d).det

def Expansion (m : ℕ → ℂ) (a w : Fin n → ℂ) : Prop :=
  ∀ k, m k = ∑ i, a i ^ k * w i

noncomputable def powers (a : Fin n → ℂ) (d : ℕ) : Matrix (Fin n) (Fin d) ℂ :=
  Matrix.of fun i j => a i ^ j.val

theorem Expansion.factor (h : Expansion m a w) (d : ℕ) :
    block m d = ((powers a d)ᵀ * diagonal w) * powers a d := by
  ext i j
  rw [block,Matrix.of_apply,h,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply,powers,Matrix.of_apply,Matrix.of_apply,pow_add]
  ring

theorem Expansion.top (h : Expansion m a w) (k : Function.Injective a) (b : ∀ i, w i ≠ 0) :
    minor m n ≠ 0 := by
  have t := det_vandermonde_ne_zero_iff.mpr k
  rw [minor,h.factor,show powers a n = vandermonde a from rfl,det_mul,det_mul,
    det_transpose,det_diagonal]
  exact mul_ne_zero (mul_ne_zero t (Finset.prod_ne_zero_iff.mpr fun i _ => b i)) t

theorem Expansion.bound (h : Expansion m a w) (k : minor m d ≠ 0) : d ≤ n := by
  have b := (block m d).rank_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr k))
  rw [Fintype.card_fin,h.factor] at b
  rw [← b]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin n))

end QINilpotent.PaperII.Hankel
