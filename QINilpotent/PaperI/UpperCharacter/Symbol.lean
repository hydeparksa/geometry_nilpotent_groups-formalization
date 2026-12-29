module

public import QINilpotent.PaperI.UpperOrdered.Theorem

/-! The scalar time equation in the mixed case. Formally only the clock has degree two. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open PaperII.FiniteType Estimates.ComplexPair

variable {ι κ Λ : Type} [Fintype ι] (a : ι → ℝ)

def formal : Axis ι κ Λ → ℕ
  | .clock => 2
  | _ => 1

noncomputable def clockRow : Row (Axis ι κ Λ) Unit :=
  term [.clock] () - ∑ i, (a i : ℂ) • term [.space (some i),.space (some i)] ()

theorem clock_pure :
    (grading formal (fun _ => 0)).pure 2 (clockRow (κ := κ) (Λ := Λ) a) := by
  apply Weights.pure.sub
  · exact term_pure _ _ _ _
  let g := grading (formal : Axis ι κ Λ → ℕ) (fun _ : Unit => 0)
  have imp (i : ι) : g.pure 2 ((a i:ℂ) • term [.space (some i),.space (some i)] ()) :=
    (term_pure formal (fun _ => 0) _ _).smul _
  intro n
  rw [_root_.map_sum]
  split
  · rename_i h
    subst n
    exact Finset.sum_congr rfl fun i _ => (imp i).at_degree
  rename_i h
  exact Finset.sum_eq_zero fun i _ => (imp i n).trans (ite_eq_right h)

theorem clock_symbol (χ : Axis ι κ Λ → ℂ) (z : Unit → ℂ)
    (h : ∀ j, j ≠ .clock → χ j = 0) :
    symbol χ z (clockRow a) = χ .clock * z () := by
  have hx (i : ι) := h (.space (some i)) (by simp)
  simp [clockRow,_root_.map_sum,symbol_term,hx]

end QINilpotent.PaperI.Upper
