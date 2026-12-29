module

public import QINilpotent.PaperI.SmoothWord.Shift

/-! The projected columns are smooth. The functionals need no topology on the space of rays. -/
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

noncomputable def power (e : ExpChart G L) (x : ℝ → L) (j : ℕ) :
    (ℝ → L) →ₗ[ℝ] (ℝ → L) where
  toFun w r := (e.ad (x r) ^ j) (w r)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

include C in
theorem project_smooth (l : List (Fin n)) (w : ℝ → L) (T : (ℝ → L) →ₗ[ℝ] Params n) :
    ContDiff ℝ ∞ (fun z => T (fun r => e.Ad (F.prod l z r) (w r))) := by
  induction l generalizing T with
  | nil => simp only [prod_nil,e.Ad_one]; exact contDiff_const
  | cons i l ih =>
    have eq (z : Params n) : (fun r => e.Ad (F.prod (i::l) z r) (w r)) =
        ∑ j ∈ Finset.range c, (z i ^ j / j.factorial) •
          power e (F.v i) j (fun r => e.Ad (F.prod l z r) (w r)) := by
      funext r
      simp only [prod_cons,e.Ad_mul,C.Ad_series,Finset.sum_apply,Pi.smul_apply]
      rfl
    simp_rw [eq,map_sum,map_smul]
    refine ContDiff.sum fun j _ => ?_
    have hj : ContDiff ℝ ∞ (fun z : Params n => z i ^ j / j.factorial) :=
      ((contDiff_apply ℝ (fun _ => ℝ) i).pow _).div_const _
    exact hj.smul (ih (T.comp (power e (F.v i) j)))

include C in
theorem column_smooth (i : Fin n) : ContDiff ℝ ∞ (fun z => F.project (F.column i z)) :=
  F.project_smooth C _ _ _

end Frame

end QINilpotent.PaperI.Window
