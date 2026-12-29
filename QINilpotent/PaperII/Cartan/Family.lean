module

public import QINilpotent.PaperII.Cartan.Cylinder
public import QINilpotent.Common.RelativeVelocity

/-! The time and space components of a smooth family in the
left frames of the source and target. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree Forms Weak ContinuousAlternatingMap
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}
    {F : ℝ → G → G} {T : ℝ → G → L}

def family (e : ExpChart G L) (F : ℝ → G → G) (p : ℝ × L) := e.exp.symm (F p.1 (e.exp p.2))

structure Motion (e : ExpChart G L) (F : ℝ → G → G) (T : ℝ → G → L) : Prop where
  sm : ContDiff ℝ ∞ (family e F)
  vel : ∀ s x, e.leftVelocity (fun t => F t x) (T s x) s

variable (h : Motion e F T)

include h in
omit [IsTopologicalGroup G] in
theorem Motion.slice (t : ℝ) : smoothMap e (F t) :=
  h.sm.comp (contDiff_const.prodMk contDiff_id)

noncomputable def total (e : ExpChart G L) (F : ℝ → G → G) (p : ℝ × L) :=
  (e.dexp (family e F p)).comp (fderiv ℝ (family e F) p)

include H h

theorem Motion.smooth_total : ContDiff ℝ ∞ (total e F) :=
  ((ExpChart.smooth_dexp H.smooth).comp h.sm).clm_comp (h.sm.fderiv_right (by simp))

theorem Motion.space (s : ℝ) (x v : L) :
    total e F (s,x) (0,v) = jacobian e (F s) (e.exp x) (e.dexp x v) := by
  rw [change_frame H (h.slice s)]
  have d := (h.sm.differentiable (by simp) (s,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id x))
  exact congrArg (e.dexp (family e F (s,x))) (DFunLike.congr_fun d.fderiv v).symm

theorem Motion.time (s : ℝ) (x : L) :
    total e F (s,x) (1,0) = T s (e.exp x) := by
  have d := (h.sm.differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  have a := d.unique ((h.vel s (e.exp x)).log H.smooth)
  rw [total,ContinuousLinearMap.comp_apply,a]
  exact ExpChart.dexp_psi H.smooth _ _

theorem Motion.smooth_time : ContDiff ℝ ∞ (fun p : ℝ × L => T p.1 (e.exp p.2)) := by
  simp_rw [← h.time H]
  exact (h.smooth_total H).clm_apply contDiff_const

theorem Motion.smooth_space :
    ContDiff ℝ ∞ (fun p : ℝ × L => jacobian e (F p.1) (e.exp p.2)) := by
  have a (s : ℝ) (x : L) : jacobian e (F s) (e.exp x) =
      (total e F (s,x)).comp ((ContinuousLinearMap.inr ℝ ℝ L).comp (e.psi x)) := by
    ext v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply,h.space H,ExpChart.dexp_psi H.smooth]
  simp_rw [a]
  exact (h.smooth_total H).clm_comp
    (contDiff_const.clm_comp ((ExpChart.smooth_psi H.smooth).comp contDiff_snd))

end QINilpotent.PaperII.Cartan
