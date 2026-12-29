module

public import QINilpotent.PaperII.Phase.Horizontal

/-! Express the first-order defect in a horizontal basis.
Each coefficient is the restriction of one invariant derivative
of the scalar function in the target. -/
@[expose] public section
namespace QINilpotent.PaperII.Phase
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open scoped ComplexConjugate

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    {J : V →L[ℝ] V} {s : Set ℂ} {f : ℂ → G} {k : ℝ≥0} {p : L → ℝ}
    {x : ℂ} {ι : Type*} {a b : ℕ}

noncomputable def component (e : ExpChart G L) (f : ℂ → G) (p : L → ℝ) (x : ℂ) : ℂ :=
  ↑(p (e.exp.symm (f x)))

noncomputable def axis (u : ℂ → V) (ξ : V →L[ℝ] ℝ) (x : ℂ) : ℂ :=
  ↑(ξ (u x))

omit [FiniteDimensional ℝ V] in
theorem regular (H : Stratified e D i c) (l : LipschitzWith k f) (t : ContDiff ℝ ∞ p) :
    LocallyLipschitz ((p ∘ e.exp.symm) ∘ f) :=
  ((t.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).locallyLipschitz.comp H.log_local).comp l.locallyLipschitz

omit [FiniteDimensional ℝ V] in
theorem axis_eval {u : ℂ → V} (du : DifferentiableAt ℝ u x) (ξ : V →L[ℝ] ℝ) (w : ℂ) :
    fderiv ℝ (axis u ξ) x w = ↑(ξ (fderiv ℝ u x w)) := by
  let A := ofRealCLM.comp ξ
  exact DFunLike.congr_fun (A.hasFDerivAt.comp x du.hasFDerivAt).fderiv w

theorem chain [Fintype ι] (H : Stratified e D i c) (l : LipschitzWith k f)
    (t : ContDiff ℝ ∞ p) (B : Basis ι ℝ V)
    (du : DifferentiableAt ℝ (H.horizontal.p ∘ f) x)
    (db : DifferentiableAt ℝ ((p ∘ e.exp.symm) ∘ f) x) (w : ℂ) :
    fderiv ℝ (component e f p) x w =
      ∑ n, component e f (leftDeriv e (i (B n)) p) x *
        fderiv ℝ (axis (H.horizontal.p ∘ f) (B.coord n).toContinuousLinearMap) x w := by
  have t' := Leaf.horizontal_chain H l (chart_smooth e t) du db w
  have z : fderiv ℝ (component e f p) x w =
      (↑(fderiv ℝ ((p ∘ e.exp.symm) ∘ f) x w) : ℂ) :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp x db.hasFDerivAt).fderiv _
  rw [z,t']
  conv_lhs => rw [← B.sum_repr (fderiv ℝ (H.horizontal.p ∘ f) x w)]
  simp only [_root_.map_sum,map_smul,smul_eq_mul,ofReal_sum,ofReal_mul,axis_eval du,component,
    leftDeriv,e.exp.apply_symm_apply]
  apply Finset.sum_congr rfl
  intro n _
  exact mul_comm _ _

theorem chain_defect [Fintype ι] (H : Stratified e D i c) (l : LipschitzWith k f)
    (t : ContDiff ℝ ∞ p) (B : Basis ι ℝ V) (d : Signed J (H.horizontal.p ∘ f) s) :
    ∀ᵐ x, defect s (component e f p) x =
      ∑ n, component e f (leftDeriv e (i (B n)) p) x *
        defect s (axis (H.horizontal.p ∘ f) (B.coord n).toContinuousLinearMap) x := by
  filter_upwards [Leaf.ae_diff (regular H l t),d] with x db u
  rw [defect,chain H l t B u.1 db,chain H l t B u.1 db,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold defect
  ring

end QINilpotent.PaperII.Phase
