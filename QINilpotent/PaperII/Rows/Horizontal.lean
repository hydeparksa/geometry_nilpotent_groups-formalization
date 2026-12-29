module

public import QINilpotent.PaperII.Rows.Regular

/-! A smooth target differential on an embedded Euclidean
space factors through the horizontal differential. Its coefficients
are locally Lipschitz on the source. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → G} {q : G → ℝ} {k l : ℝ≥0} {x : E}
open Weak

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem velocity_eval {w : ℝ → G} {X : L} {t : ℝ}
    (law : smoothLaw e) (hq : smooth e q) (h : e.leftVelocity w X t) :
    HasDerivAt (fun s => q (w s)) (gradient e q (w t) X) t := by
  let a (s) := e.exp.symm ((w t)⁻¹ * w s)
  have at0 : a t = 0 := by simp [a,← e.zero]
  have z : HasDerivAt a X t := h
  have sm := (law.translate hq (w t)).differentiable (by simp) (a t)
  have j := sm.hasFDerivAt.comp_hasDerivAt t z
  rw [at0] at j
  simpa only [Function.comp_def,a,e.exp.apply_symm_apply,mul_inv_cancel_left] using! j

theorem horizontal_chain (H : Stratified e D i c) (hf : LipschitzWith k f) (hq : smooth e q)
    (du : DifferentiableAt ℝ (H.horizontal.p ∘ f) x)
    (db : DifferentiableAt ℝ (q ∘ f) x) (w : E) :
    fderiv ℝ (q ∘ f) x w = gradient e q (f x)
      (i (fderiv ℝ (H.horizontal.p ∘ f) x w)) := by
  let m (t : ℝ) := x + t • w
  have d : HasDerivAt m w 0 := by
    simpa [m] using! (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
  have eq : m 0 = x := by simp [m]
  have a : HasDerivAt (fun t => H.horizontal.p (f (m t)))
      (fderiv ℝ (H.horizontal.p ∘ f) x w) 0 :=
    (show HasFDerivAt (H.horizontal.p ∘ f) (fderiv ℝ (H.horizontal.p ∘ f) x) (m 0) by
      rw [eq]; exact du.hasFDerivAt).comp_hasDerivAt _ d
  have b : HasDerivAt (fun t => q (f (m t))) (fderiv ℝ (q ∘ f) x w) 0 :=
    (show HasFDerivAt (q ∘ f) (fderiv ℝ (q ∘ f) x) (m 0) by
      rw [eq]; exact db.hasFDerivAt).comp_hasDerivAt _ d
  have l : LocallyLipschitz m :=
    (show ContDiff ℝ 1 m by unfold m; fun_prop).locallyLipschitz
  have j := velocity_eval H.smooth hq (H.lift_velocity
    (f := f ∘ m) (hf.locallyLipschitz.comp l) a)
  simpa only [Function.comp_apply,eq] using b.unique j

omit [NormedSpace ℝ E] in
theorem horizontal_local (H : Stratified e D i c) (hf : LipschitzWith k f) (hq : smooth e q) :
    LocallyLipschitz (fun x => (gradient e q (f x)).comp i.toContinuousLinearMap) := by
  have t : ContDiff ℝ ∞ (fun z => (gradient e q (e.exp z)).comp i.toContinuousLinearMap) :=
    ContDiff.clm_comp (hq.gradient H.smooth) contDiff_const
  have u := (t.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).locallyLipschitz.comp
    (H.log_local.comp hf.locallyLipschitz)
  simpa only [Function.comp_def,e.exp.apply_symm_apply] using! u

end QINilpotent.PaperII.Leaf
