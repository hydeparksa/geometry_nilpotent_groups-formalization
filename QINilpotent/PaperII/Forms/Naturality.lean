module

public import QINilpotent.PaperII.Forms.Complex

/-! Pullback commutes with the exterior differential. Express the
left differential in ordinary coordinates and apply the smooth
pullback formula there. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}
    [FiniteDimensional ℝ L]
    {F : G → G} {u : G → Form L n}

noncomputable def pull (e : ExpChart G L) (F : G → G) (u : G → Form L n) (x : G) :=
  (u (F x)).compContinuousLinearMap (jacobian e F x)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem compose {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : G → Z} (hf : smooth e f) (hF : smoothMap e F) : smooth e (f ∘ F) := by
  have sm := ContDiff.comp (show ContDiff ℝ ∞ (f ∘ e.exp) from hf)
    (show ContDiff ℝ ∞ ((e.exp.symm ∘ F) ∘ e.exp) from hF)
  simpa only [smooth,Function.comp_def,e.exp.apply_symm_apply] using sm

include H in
theorem pull_smooth (hF : smoothMap e F) (hu : smooth e u) : smooth e (pull e F u) :=
  smooth_pull (compose hu hF) (hF.smooth_jacobian H.smooth)

omit [FiniteDimensional ℝ L] in
include H in
theorem change_frame (hF : smoothMap e F) (x v : L) :
    jacobian e F (e.exp x) (e.dexp x v) =
      e.dexp (e.exp.symm (F (e.exp x))) (fderiv ℝ ((e.exp.symm ∘ F) ∘ e.exp) x v) := by
  have eq := der_left H (show smooth e (e.exp.symm ∘ F) from hF) x (e.dexp x v)
  rw [left,ExpChart.psi_dexp H.smooth,field] at eq
  rw [hF.formula H.smooth,ContinuousLinearMap.comp_apply,← eq]

omit [FiniteDimensional ℝ L] in
include H in
theorem chart_pull (hF : smoothMap e F) (u : G → Form L n) :
    chart e (pull e F u) = fun x =>
      (chart e u (e.exp.symm (F (e.exp x)))).compContinuousLinearMap
        (fderiv ℝ ((e.exp.symm ∘ F) ∘ e.exp) x) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [chart,pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,e.exp.apply_symm_apply,change_frame H hF]

omit [FiniteDimensional ℝ L] in
include H in
theorem chart_injective (n : ℕ) : Function.Injective (chart (n := n) e) := by
  intro a b eq
  funext g
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  apply ContinuousAlternatingMap.ext
  intro v
  rw [← chart_left H a,← chart_left H b,eq]

include H in
theorem natural (hF : smoothMap e F) (hu : smooth e u) :
    exterior e (pull e F u) = pull e F (exterior e u) := by
  apply chart_injective H
  rw [chart_exterior H,chart_pull H hF,chart_pull H hF,chart_exterior H]
  funext x
  have sm : ContDiff ℝ ∞ ((e.exp.symm ∘ F) ∘ e.exp) := hF
  exact extDeriv_pullback (f := (e.exp.symm ∘ F) ∘ e.exp)
    ((smooth_chart H hu).differentiable (by simp) _) sm.contDiffAt (by simp)

include H in
theorem pull_closed (hF : smoothMap e F) {α : Form L n} (h : Closed e α) :
    exterior e (pull e F (fun _ => α)) = 0 := by
  rw [natural H hF (u := fun _ => α) contDiff_const,invariant H,show ce e α = 0 from h]
  rfl

end QINilpotent.PaperII.Forms
