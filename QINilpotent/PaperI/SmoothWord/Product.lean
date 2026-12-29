module

public import QINilpotent.PaperI.SmoothWord.Frame

/-! The ordered product and its logarithmic columns in the common frame. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

namespace Frame
variable {n : ℕ} (F : Frame e n)

noncomputable def prod (l : List (Fin n)) (z : Params n) (r : ℝ) : G :=
  (l.map fun i => e.exp (z i • F.v i r)).prod

theorem prod_nil (z : Params n) (r : ℝ) : F.prod [] z r = 1 := rfl

theorem prod_cons (j : Fin n) (l : List (Fin n)) (z : Params n) (r : ℝ) :
    F.prod (j :: l) z r = e.exp (z j • F.v j r) * F.prod l z r := rfl

theorem prod_zero (l : List (Fin n)) (r : ℝ) : F.prod l 0 r = 1 := by
  induction l with
  | nil => exact F.prod_nil _ _
  | cons j l ih => simp only [prod_cons,Pi.zero_apply,zero_smul,e.zero,one_mul,ih]

theorem prod_cont (l : List (Fin n)) (r : ℝ) : Continuous (fun z => F.prod l z r) := by
  induction l with
  | nil => exact continuous_const
  | cons j l ih => exact (e.exp.continuous.comp
      ((continuous_apply j).smul continuous_const)).mul ih

theorem prod_word (l : List (Fin n)) (z : Params n) : Word e (F.prod l z) := by
  induction l with
  | nil => exact .one
  | cons j l ih => exact ((F.ax j).word (z j)).mul ih

def before (i : Fin n) (l : List (Fin n)) := l.takeWhile (· != i)

noncomputable def column (i : Fin n) (z : Params n) (r : ℝ) :=
  e.Ad (F.prod (before i (List.finRange n)) z r) (F.v i r)

theorem column_zero (i : Fin n) : F.column i 0 = F.v i := by
  funext r
  rw [column,prod_zero,e.Ad_one]

theorem column_axis (i : Fin n) (z : Params n) : Axis e (F.column i z) :=
  (F.ax i).rotate (F.prod_word _ z)

theorem column_cont (i : Fin n) (r : ℝ) : Continuous (fun z => F.column i z r) := by
  rw [e.exp.isEmbedding.continuous_iff]
  simp only [Function.comp_def,column,e.exp_Ad]
  exact ((F.prod_cont _ r).mul continuous_const).mul (F.prod_cont _ r).inv

end Frame

end QINilpotent.PaperI.Window
