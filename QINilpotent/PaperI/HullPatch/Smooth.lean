module

public import QINilpotent.PaperI.HullPatch.Products

/-! The local charts are jointly smooth in the parameters and in the argument. All derivatives at the identity therefore depend continuously on the parameters. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}

variable (law : smoothLaw e) (out : smoothLaw d) {n : ℕ}

include law out

theorem chart_smooth : ContDiff ℝ ∞ (Function.uncurry (chart e d (n := n))) := by
  let E := (Fin n → L × M) × L
  have hh (l : List (Fin n)) (v : E → M) (hv : ContDiff ℝ ∞ v) :
      ContDiff ℝ ∞ (fun z : E =>
        l.foldl (fun u i => update e d z.2 u (z.1 i)) (v z)) := by
    induction l generalizing v with
    | nil => exact hv
    | cons i l ih =>
      apply ih (fun z => update e d z.2 (v z) (z.1 i))
      have hc : ContDiff ℝ ∞ (fun z : E => z.1 i) :=
        (contDiff_apply ℝ (fun _ => L × M) i).comp contDiff_fst
      have hw : ContDiff ℝ ∞ (fun z : E => bump L (e.product ((z.1 i).1,z.2))) :=
        (bump L).contDiff.comp (ContDiff.comp (g := e.product) law (hc.fst.prodMk contDiff_snd))
      exact ContDiff.comp (g := d.product) out (hv.prodMk
        (hw.smul (ContDiff.comp (g := d.product) out (hv.neg.prodMk hc.snd))))
  exact hh _ _ contDiff_const

theorem centred_smooth : ContDiff ℝ ∞ (Function.uncurry (centred e d (n := n))) := by
  have h := chart_smooth (n := n) law out
  exact ContDiff.comp (g := d.product) out ((h.comp (contDiff_fst.prodMk contDiff_const)).neg.prodMk h)

theorem centred_slice (p : Fin n → L × M) : ContDiff ℝ ∞ (centred e d p) := by
  have hc : ContDiff ℝ ∞ (fun t : L => (p,t)) := contDiff_const.prodMk contDiff_id
  have h := (centred_smooth (n := n) law out).comp hc
  exact h

theorem centred_derivative :
    Continuous (fun p : Fin n → L × M => fderiv ℝ (centred e d p) 0) :=
  ((centred_smooth (n := n) law out).fderiv (contDiff_const (n := ∞)) (by simp)).continuous

omit law out in
theorem centred_zero (e : ExpChart G L) (d : ExpChart H M) (p : Fin n → L × M) :
    centred e d p 0 = 0 := by
  rw [centred,ExpChart.product,d.neg,inv_mul_cancel,log_one]

end QINilpotent.PaperI.Hull
