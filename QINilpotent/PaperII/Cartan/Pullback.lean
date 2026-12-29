module

public import QINilpotent.PaperII.Cartan.Family

/-! Pull back an invariant closed form to space-time. Its
spatial slice is the ordinary pullback and the contraction with
the time vector inserts the left velocity. -/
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
    [FiniteDimensional ℝ L]
    {α : Form L (n+1)} (h : Motion e F T)

noncomputable def lifted (e : ExpChart G L) (F : ℝ → G → G) (α : Form L (n+1))
    (p : ℝ × L) := α.compContinuousLinearMap (total e F p)

noncomputable def insertion (e : ExpChart G L) (F : G → G) (T : G → L)
    (α : Form L (n+1)) (x : G) :=
  (α.curryLeft (T x)).compContinuousLinearMap (jacobian e F x)

include H h

theorem Motion.smooth_lifted (α : Form L (n+1)) : ContDiff ℝ ∞ (lifted e F α) := by
  apply smooth_of_eval
  intro v
  exact α.toContinuousMultilinearMap.contDiff.comp (f := fun p j => total e F p (v j))
    (contDiff_pi.mpr fun _ => (h.smooth_total H).clm_apply contDiff_const)

theorem Motion.closed_lifted (ha : Closed e α) (p : ℝ × L) :
    extDeriv (lifted e F α) p = 0 := by
  have sm := smooth_chart H (u := fun _ => α) contDiff_const
  have eq := extDeriv_pullback ((sm.differentiable (by simp)) (family e F p))
    (h.sm.contDiffAt (x := p)) (by simp)
  rw [← chart_exterior H,Forms.invariant H,show ce e α = 0 from ha] at eq
  exact eq

theorem Motion.smooth_insertion (α : Form L (n+1)) (t : ℝ) :
    smooth e (insertion e (F t) (T t) α) :=
  smooth_pull (α.curryLeft.contDiff.comp ((h.smooth_time H).comp
    (contDiff_const.prodMk contDiff_id))) ((h.slice t).smooth_jacobian H.smooth)

omit [FiniteDimensional ℝ L] in
theorem Motion.pull_time (α : Form L (n+1)) (t : ℝ) (x : L) (v : Fin n → L) :
    chart e (insertion e (F t) (T t) α) x v =
      lifted e F α (t,x) (Matrix.vecCons (1,0) (fun j => (0,v j))) := by
  simp only [chart,insertion,lifted,compContinuousLinearMap_apply,curryLeft_apply_apply]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => simp [h.time H]
  | succ k => simp [h.space H]

omit [FiniteDimensional ℝ L] in
theorem Motion.pull_space (α : Form L (n+1)) (t : ℝ) (x : L) (v : Fin (n+1) → L) :
    lifted e F α (t,x) (fun j => (0,left e (v j) x)) =
      α.compContinuousLinearMap (jacobian e (F t) (e.exp x)) v := by
  simp only [lifted,compContinuousLinearMap_apply,Function.comp_def,h.space H,
    left,ExpChart.dexp_psi H.smooth]

theorem Motion.variation (ha : Closed e α) (t : ℝ) (x : G) :
    HasDerivAt (fun s => α.compContinuousLinearMap (jacobian e (F s) x))
      (exterior e (insertion e (F t) (T t) α) x) t := by
  obtain ⟨y,rfl⟩ := e.exp.surjective x
  have sm := smooth_pull (contDiff_const (c := α))
    ((h.smooth_space H).comp (contDiff_id.prodMk (contDiff_const (c := y))))
  have d := (sm.differentiable (by simp) t).hasDerivAt
  refine d.congr_deriv ?_
  apply ContinuousAlternatingMap.ext
  intro v
  have eq := slice_deriv (h.smooth_lifted H α) (h.closed_lifted H ha) t
    (smooth_chart H (h.smooth_insertion H α t)) (h.pull_time H α t) y
    (fun j => left e (v j) y)
  simp only [h.pull_space H,← chart_exterior H,chart_left H] at eq
  exact ((simple v).hasFDerivAt.comp_hasDerivAt t d).unique eq

end QINilpotent.PaperII.Cartan
