module

public import QINilpotent.PaperII.ChartPolynomial.Scalar
public import QINilpotent.Common.InverseDexp

/-! Polynomial changes of frame. Both series are finite by the
central filtration, with no choice of homogeneous coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.ChartPolynomial
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [FiniteDimensional ℝ V]
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {x : G} {v : V} {p q : G → E} {r : G → ℝ} {a : G → Z}

theorem dexp (C : CentralFiltration e c) : PolynomialMap e.dexp := by
  let m := fun (j : ℕ) (x : L) =>
    ((↑(j+1).factorial : ℝ)⁻¹) • (e.ad (-x) ^ j)
  have eq : e.dexp = fun x => ∑ j ∈ Finset.range c, m j x := by
    funext x
    apply ContinuousLinearMap.ext
    intro y
    have t := _root_.map_sum (ContinuousLinearMap.apply ℝ L y) (fun j => m j x) (Finset.range c)
    exact (C.dexp_series x y).trans t.symm
  rw [eq]
  have z : PolynomialMap (fun x => e.ad (-x)) :=
    PolynomialMap.identity.neg.map e.ad.toLinearMap
  exact .sum _ fun j _ => (PolynomialMap.const _).smul (z.pow j)

theorem psi (C : CentralFiltration e c) (v : L) : PolynomialMap (fun x => e.psi x v) := by
  simp_rw [C.psi_series]
  have z := (PolynomialMap.const (1 : L →L[ℝ] L)).sub (dexp C)
  exact .sum _ fun j _ => (z.pow j).map (ContinuousLinearMap.apply ℝ L v).toLinearMap

theorem derivative {f : L → E} {u : L → L} (h : PolynomialMap f)
    (k : PolynomialMap u) : PolynomialMap (fun x => fderiv ℝ f x (u x)) := by
  induction h with
  | const a =>
    simp only [fderiv_fun_const]
    exact .const _
  | add p q a b =>
    simp only [fderiv_fun_add (p.smooth.differentiable (by simp) _)
      (q.smooth.differentiable (by simp) _)]
    exact .add a b
  | @factor l f p a =>
    have t (x : L) : fderiv ℝ (fun y => l y • f y) x (u x) =
        l x • fderiv ℝ f x (u x) + l (u x) • f x := by
      exact congrArg (fun T : L →L[ℝ] E => T (u x))
        (l.toContinuousLinearMap.hasFDerivAt.smul (p.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
    simp_rw [t]
    exact .add (.factor _ a) ((k.map l).smul p)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem gradient_exp (h : smoothLaw e) (hp : Weak.smooth e p) (x v : L) :
    gradient e p (e.exp x) v = fderiv ℝ (p ∘ e.exp) x (e.psi x v) := by
  let f (z : L) := e.product (x,z)
  have f0 : f 0 = x := by simp [f,ExpChart.product,e.zero]
  have t : HasFDerivAt (p ∘ e.exp) (fderiv ℝ (p ∘ e.exp) x) (f 0) := by
    rw [f0]
    exact (hp.differentiable (by simp) _).hasFDerivAt
  have b := t.comp 0 (show HasFDerivAt f (e.psi x) 0 from ExpChart.left_at_zero h x)
  simpa only [gradient,Function.comp_def,f,ExpChart.product,e.exp.apply_symm_apply] using!
    congrArg (fun T : L →L[ℝ] E => T v) b.fderiv

theorem IsPoly.diff (H : Stratified e D i c) (h : IsPoly e p) :
    IsPoly e (Admissible.diff e i p) := by
  apply IsPoly.of_eval
  intro v
  have k := derivative (f := p ∘ e.exp) h (psi H.central (i v))
  unfold IsPoly
  simp only [Function.comp_def,diff_smooth (stratifiedLaw H) i h.smooth,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,gradient_exp (stratifiedLaw H) h.smooth]
  exact k

end QINilpotent.PaperII.ChartPolynomial
