module

public import QINilpotent.PaperI.SmoothWord.Product

/-! A parameter translation is a left multiplication, exactly and at every radius. -/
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

theorem unchanged {l : List (Fin n)} {i : Fin n} (hi : i ∉ l) (z : Params n) (r t : ℝ) :
    F.prod l (z + t • unit i) r = F.prod l z r := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [prod_cons,prod_cons,ih hi.2]
    simp [unit,Ne.symm hi.1]

theorem translate {l : List (Fin n)} {i : Fin n} (hl : l.Nodup) (hi : i ∈ l)
    (z : Params n) (r t : ℝ) :
    F.prod l (z + t • unit i) r =
      e.exp (t • e.Ad (F.prod (before i l) z r) (F.v i r)) * F.prod l z r := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    by_cases h : i = j
    · subst j
      rw [prod_cons,prod_cons,F.unchanged hj]
      simp only [before,List.takeWhile_cons,bne_self_eq_false,Bool.false_eq_true,
        ↓reduceIte,prod_nil,e.Ad_one,Pi.add_apply,Pi.smul_apply,unit,Pi.single_eq_same,
        smul_eq_mul,mul_one]
      rw [add_comm,e.line,mul_assoc]
    · have eq : before i (j :: l) = j :: before i l := by simp [before,Ne.symm h]
      rw [prod_cons,prod_cons,eq,prod_cons,ih hl ((List.mem_cons.mp hi).resolve_left h)]
      simp only [unit,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm h),smul_zero,
        add_zero,e.Ad_mul,← map_smul,e.exp_Ad]
      group

noncomputable def sample (z : Params n) (r : ℝ) := F.prod (List.finRange n) z r

theorem shift (i : Fin n) (z : Params n) (r t : ℝ) :
    F.sample (z + t • unit i) r = e.exp (t • F.column i z r) * F.sample z r :=
  F.translate (List.nodup_finRange _) (List.mem_finRange i) z r t

end Frame

end QINilpotent.PaperI.Window
