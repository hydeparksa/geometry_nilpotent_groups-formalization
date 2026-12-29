module

public import QINilpotent.PaperII.AuditLength.Metric

/-! A smooth map carrying horizontal lines to horizontal lines of
proportional speed scales the cost of each horizontal arc accordingly. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Length
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    {D : Dilations G} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [IsIsometricSMul G G]

include H

omit H [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [IsIsometricSMul G G]
    [IsTopologicalGroup G] in
theorem transport {A : G → G} {r : ℝ} (law : smoothLaw e)
    (sm : smooth e (e.exp.symm ∘ A))
    (h : ∀ g (t : ℝ) v, A (g * e.exp (t • i v)) = A g * e.exp (t • i (r • v)))
    {f : ℝ → L} {v : V} {s : ℝ}
    (d : HasDerivAt f (e.psi (f s) (i v)) s) :
    let a := (e.exp.symm ∘ A) ∘ e.exp
    HasDerivAt (a ∘ f) (e.psi (a (f s)) (i (r • v))) s := by
  intro a
  let g := e.exp (f s)
  have l := tangent_line law g (i v) 0
  simp only [g,zero_smul,e.zero,mul_one,e.exp.symm_apply_apply] at l
  have b : HasFDerivAt a (fderiv ℝ a (f s)) (f s) :=
    (ContDiff.differentiable sm (by simp) _).hasFDerivAt
  have w : HasFDerivAt a (fderiv ℝ a (f s))
      (e.exp.symm (e.exp (f s) * e.exp ((0:ℝ) • i v))) := by simpa [e.zero] using b
  have y := w.comp_hasDerivAt 0 l
  simp only [a,Function.comp_def,e.exp.apply_symm_apply,h] at y
  have t := tangent_line law (A g) (i (r • v)) 0
  simp only [g,zero_smul,e.zero,mul_one] at t
  change HasDerivAt (a ∘ f) (e.psi (e.exp.symm (A (e.exp (f s)))) (i (r • v))) s
  rw [← y.unique t]
  exact b.comp_hasDerivAt s d

theorem scale_le {A : G → G} {r : ℝ} (p : 0 < r)
    (sm : smooth e (e.exp.symm ∘ A))
    (h : ∀ g (t : ℝ) v, A (g * e.exp (t • i v)) = A g * e.exp (t • i (r • v)))
    (x y : G) : horizontalDist e i (A x) (A y) ≤ r * horizontalDist e i x y := by
  rw [← div_le_iff₀' p]
  apply le_csInf (connected H x y)
  rintro _ ⟨s,f,v,a,rfl⟩
  rw [div_le_iff₀' p]
  obtain ⟨R,b⟩ := a.ac.exists_bound
  obtain ⟨K,k⟩ := (ContDiff.contDiffOn sm).exists_lipschitzOnWith
    (by simp) (convex_closedBall (0:L) R) (isCompact_closedBall _ _)
  have ac := k.comp_absolutelyContinuousOnInterval
    (fun t ht => mem_closedBall_zero_iff.mpr (b t ht)) a.ac
  apply le_cost
  refine ⟨s,_,fun t => r • v t,⟨a.duration,ac,?_,?_,?_,?_⟩,?_⟩
  · simpa only [norm_smul,Real.norm_of_nonneg p.le] using a.speed.const_mul r
  · filter_upwards [a.horizontal] with t d ht
    exact transport H.smooth sm h (d ht)
  · simp only [Function.comp_apply,e.exp.apply_symm_apply,a.start]
  · simp only [Function.comp_apply,e.exp.apply_symm_apply,a.finish]
  simp only [norm_smul,Real.norm_of_nonneg p.le,intervalIntegral.integral_const_mul]

end QINilpotent.PaperII.Audit.Length
