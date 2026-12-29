module

public import QINilpotent.PaperI.NetWords.Points

/-! The first paths along a moving segment are controlled uniformly over the unit time interval. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [IsIsometricSMul G G]
variable {Ω E : Type*} [NormedAddCommGroup E]
variable {K : ℝ≥0} {f : Ω → E → G → V}
    (ctrl : Controlled (fun ω (p : E × L) => f ω p.1 (e.exp p.2)))
    (lip : ∀ ω x, LipschitzWith K (f ω x))
    {g : Ω → E → G} {v : Ω → E → V}
    (base : Controlled (fun ω x => e.exp.symm (g ω x))) (lettr : Controlled v)

include H ctrl base lettr
omit [IsIsometricSMul G G]

theorem controlled_segment :
    Controlled (fun z : Ω × Icc (0:ℝ) 1 => fun x =>
      f z.1 x (path H.horizontal (g z.1 x) (v z.1 x) z.2.val)) := by
  let Ω' := Ω × Icc (0:ℝ) 1
  let t (z : Ω') := z.2.val
  have ct : Controlled (fun z : Ω' => fun _ : E => t z) :=
    .const (B := 1) fun z => by rw [Real.norm_eq_abs,abs_of_nonneg z.2.property.1]; exact z.2.property.2
  have cv : Controlled (fun z : Ω' => fun x => t z • v z.1 x) :=
    controlled_smul.comp (ct.pair (lettr.pull Prod.fst))
  let a := fun z : Ω' => fun x => path H.horizontal (g z.1 x) (v z.1 x) z.2.val
  have ca : Controlled (fun z : Ω' => fun x => e.exp.symm (a z x)) :=
    controlled_mul H (f := fun z : Ω' => g z.1)
      (g := fun z x => H.horizontal.lift (t z • v z.1 x))
      (base.pull Prod.fst) (controlled_letter H cv)
  have hc := (ctrl.pull (fun z : Ω' => z.1)).comp (Controlled.id.pair ca)
  simpa only [e.exp.apply_symm_apply] using hc

end QINilpotent.PaperI.Geometry
