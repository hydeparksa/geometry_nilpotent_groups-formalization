module

public import QINilpotent.PaperI.ScaleGraded.Generate
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A fixed finite word in horizontal directions. Only the segment lengths depend on the parameter. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology PaperII
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

inductive Word : (ℝ × L → L) → Prop
  | ray (x : L) {a : L → ℝ} (h : PolynomialMap a) : Word (fun p => a p.2 • P.pr 0 x)
  | join {f g} : Word f → Word g → Word (fun p => P.prod p.1 (f p) (g p))

variable {P} {f g : ℝ × L → L}

theorem Word.poly (h : P.Word f) : PolynomialMap f := by
  induction h with
  | ray x ha =>
    exact (ha.comp (PolynomialMap.linear (LinearMap.snd ℝ ℝ L))).smul (.const _)
  | join _ _ a b => exact P.poly_prod (.linear (LinearMap.fst ℝ ℝ L)) a b

variable (P)

theorem word_zero : P.Word (fun _ => 0) := by
  simpa only [zero_smul] using Word.ray (P := P) 0 (PolynomialMap.const 0)

theorem word_fixed (x : L) : P.Word (fun _ => P.pr 0 x) := by
  simpa only [one_smul] using Word.ray (P := P) x (PolynomialMap.const 1)

theorem word_move (x : L) (h : P.Word f) :
    P.Word (fun p => P.prod p.1 (P.prod p.1 (P.pr 0 x) (f p)) (-(P.pr 0 x))) := by
  simpa only [map_neg] using ((P.word_fixed x).join h).join (P.word_fixed (-x))

theorem prod_inv_right (t : ℝ) (x : L) : P.prod t x (-x) = 0 := by
  simpa only [neg_neg] using P.prod_neg t (-x)

end Split

end QINilpotent.PaperI.Scaling
