module

public import QINilpotent.PaperI.HullNet.Interpolation

/-! One interpolation step in logarithmic coordinates. The parameters are the site and its value, both measured from the centre of the chart. -/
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

noncomputable def update (e : ExpChart G L) (d : ExpChart H M) (t : L) (u : M) (a : L × M) : M :=
  d.product (u,bump L (e.product (a.1,t)) • d.product (-u,a.2))

noncomputable def chart (e : ExpChart G L) (d : ExpChart H M) {n : ℕ}
    (p : Fin n → L × M) (t : L) : M :=
  (List.finRange n).foldl (fun u i => update e d t u (p i)) 0

noncomputable def centred (e : ExpChart G L) (d : ExpChart H M) {n : ℕ}
    (p : Fin n → L × M) (t : L) : M :=
  d.product (-chart e d p 0,chart e d p t)

noncomputable def label (e : ExpChart G L) (d : ExpChart H M) (f : G → H) (x y : G) : L × M :=
  (e.exp.symm (y⁻¹*x),d.exp.symm ((f x)⁻¹*f y))

theorem update_eq (e : ExpChart G L) (d : ExpChart H M) (f : G → H) (x y : G) (t : L) (w : H) :
    update e d t (d.exp.symm ((f x)⁻¹*w)) (label e d f x y) =
      d.exp.symm ((f x)⁻¹ * step e d f (x * e.exp t) w y) := by
  simp only [update,label,ExpChart.product,step,blend,weight,e.exp.apply_symm_apply,
    d.exp.apply_symm_apply,d.neg,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

theorem chart_eq (e : ExpChart G L) (d : ExpChart H M) (f : G → H) (x : G) (a : List G) (t : L) :
    chart e d ((label e d f x) ∘ a.get) t =
      d.exp.symm ((f x)⁻¹ * a.foldl (step e d f (x * e.exp t)) (f x)) := by
  have hh (l : List G) (w : H) :
      l.foldl (fun u i => update e d t u (label e d f x i)) (d.exp.symm ((f x)⁻¹*w)) =
        d.exp.symm ((f x)⁻¹ * l.foldl (step e d f (x * e.exp t)) w) := by
    induction l generalizing w with
    | nil => rfl
    | cons y l ih => rw [List.foldl_cons,update_eq,List.foldl_cons,ih]
  have he := hh a (f x)
  rw [inv_mul_cancel,log_one] at he
  rw [chart,← he]
  exact (List.foldl_map (f := a.get)
    (g := fun u i => update e d t u (label e d f x i))
    (l := List.finRange a.length) (init := 0)).symm.trans
      (by rw [List.map_get_finRange])

end QINilpotent.PaperI.Hull
