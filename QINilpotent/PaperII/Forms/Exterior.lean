module

public import QINilpotent.PaperII.Forms.Frame

/-! Exterior differentiation in the left frame. The derivative of the
coefficient is alternated, and the remaining sum is precisely the
Chevalley–Eilenberg differential. -/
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
    {u : G → Form L n}

noncomputable def chart (e : ExpChart G L) (u : G → Form L n) (x : L) :=
  (u (e.exp x)).compContinuousLinearMap (e.dexp x)

noncomputable def exterior (e : ExpChart G L) (u : G → Form L n) (g : G) :=
  (extDeriv (chart e u) (e.exp.symm g)).compContinuousLinearMap (e.psi (e.exp.symm g))

noncomputable def alt (u : L →L[ℝ] Form L n) : Form L (n+1) :=
  ContinuousAlternatingMap.alternatizeUncurryFin u

noncomputable def ce (e : ExpChart G L) (α : Form L n) :=
  exterior e (fun _ => α) 1

def Closed (e : ExpChart G L) (α : Form L n) : Prop := ce e α = 0

def Cycle (e : ExpChart G L) (C : Chain L (n+1)) : Prop :=
  ∀ α : Form L n, C (ce e α) = 0

include H in
theorem smooth_chart (hu : smooth e u) : ContDiff ℝ ∞ (chart e u) :=
  smooth_pull hu (ExpChart.smooth_dexp H.smooth)

omit [FiniteDimensional ℝ L] in
include H in
theorem chart_left (u : G → Form L n) (x : L) (v : Fin n → L) :
    chart e u x (fun j => left e (v j) x) = u (e.exp x) v := by
  simp only [chart,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,left,ExpChart.dexp_psi H.smooth]

omit [FiniteDimensional ℝ L] in
include H in
theorem chart_derivative (hu : smooth e u) (x a : L) (v : Fin n → L) :
    fderiv ℝ (fun z => chart e u z (fun j => left e (v j) z)) x (left e a x) =
      gradient e u (e.exp x) a v := by
  simp only [chart_left H]
  have c := ContDiff.differentiable (show ContDiff ℝ ∞ (u ∘ e.exp) from hu) (by simp) x
  have eq := (simple v).hasFDerivAt.comp x c.hasFDerivAt
  have d := DFunLike.congr_fun eq.fderiv (left e a x)
  rw [ContinuousLinearMap.comp_apply,der_left H hu] at d
  exact d

noncomputable def terms (e : ExpChart G L) (α : Form L (n+1)) (v : Fin (n+2) → L) :=
  ∑ j : Fin (n+1), ∑ k ≥ j, (-1)^(j.val+k.val) •
    α (Matrix.vecCons (e.ad (v j.castSucc) (v k.succ)) (k.removeNth (j.castSucc.removeNth v)))

include H in
theorem frame_formula {u : G → Form L (n+1)} (hu : smooth e u) (x : L) (v : Fin (n+2) → L) :
    exterior e u (e.exp x) v = alt (gradient e u (e.exp x)) v - terms e (u (e.exp x)) v := by
  let V := fun j => left e (v j)
  have hc := (smooth_chart H hu).differentiable (by simp) x
  have hv (j) := (smooth_left H (v j)).differentiable (by simp) x
  rw [exterior,e.exp.symm_apply_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have eq := extDeriv_apply_vectorField (V := V) hc hv
  refine eq.trans ?_
  rw [alt,ContinuousAlternatingMap.alternatizeUncurryFin_apply,terms]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => congrArg ((-1)^j.val • ·)
      (chart_derivative H hu x (v j) (j.removeNth v))
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    unfold V
    rw [bracket_frame H]
    have a (b : L) (w : Fin n → L) :
        Matrix.vecCons (left e b x) (fun d => left e (w d) x) =
          fun m => left e (Matrix.vecCons b w m) x := by
      funext m
      cases m using Fin.cases <;> simp
    rw [← chart_left H u]
    exact congrArg (fun z => (-1)^(j.val+k.val) • chart e u x z)
      (a _ (k.removeNth (j.castSucc.removeNth v)))

include H in
theorem frame_zero {u : G → Form L 0} (hu : smooth e u) (x : L) (v : Fin 1 → L) :
    exterior e u (e.exp x) v = alt (gradient e u (e.exp x)) v := by
  have hc := (smooth_chart H hu).differentiable (by simp) x
  have hv (j) := (smooth_left H (v j)).differentiable (by simp) x
  have eq := extDeriv_apply_vectorField_of_pairwise_commute (V := fun j => left e (v j)) hc hv
    (by intro j k h; omega)
  rw [exterior,e.exp.symm_apply_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    alt,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  exact eq.trans (Finset.sum_congr rfl fun j _ => congrArg ((-1)^j.val • ·)
    (chart_derivative H hu x (v j) (j.removeNth v)))

end QINilpotent.PaperII.Forms
