module

public import QINilpotent.PaperII.Phase.Constant

/-! A bilipschitz plane satisfying the signed equation
obeys the ordinary equation for one fixed complex structure. -/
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

def Alternatives (J : V →L[ℝ] V) (u : ℂ → V) : Prop :=
  ∀ᵐ x, fderiv ℝ u x 1 ≠ 0 ∧
    (fderiv ℝ u x I = J (fderiv ℝ u x 1) ∨ fderiv ℝ u x I = -J (fderiv ℝ u x 1))

theorem Alternatives.select {u : ℂ → V} (h : Alternatives J u) :
    ∃ s, MeasurableSet s ∧ Signed J u s := by
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let S := {x | fderiv ℝ u x I = J (fderiv ℝ u x 1)}
  have w (z : ℂ) : Measurable (fun x => fderiv ℝ u x z) :=
    (ContinuousLinearMap.apply ℝ V z).continuous.measurable.comp (measurable_fderiv ℝ u)
  refine ⟨S,measurableSet_eq_fun (w I) (J.continuous.measurable.comp (w 1)),?_⟩
  filter_upwards [h] with x t
  refine ⟨?_,t.1,?_⟩
  · by_contra v
    exact t.1 (by rw [fderiv_zero_of_not_differentiableAt v]; rfl)
  by_cases a : x ∈ S
  · simpa only [sign,ite_eq_left a,one_smul] using (show fderiv ℝ u x I = _ from a)
  simpa only [sign,ite_eq_right a,neg_smul,one_smul] using t.2.resolve_left a

theorem fixed (H : Stratified e D i c) (a : LipschitzWith k f) {l : ℝ≥0}
    (b : AntilipschitzWith l f) (j : ∀ v, J (J v) = -v)
    (h : Alternatives J (H.horizontal.p ∘ f)) :
    ∃ K : V →L[ℝ] V, (∀ v, K (K v) = -v) ∧
      ∀ᵐ x, fderiv ℝ (H.horizontal.p ∘ f) x I = K (fderiv ℝ (H.horizontal.p ∘ f) x 1) := by
  obtain ⟨s,m,d⟩ := h.select
  rcases constant H a b j d m with u|u
  · refine ⟨J,j,?_⟩
    filter_upwards [u,d] with x e t using by simpa [sign,e] using t.2.2
  refine ⟨-J,fun v => by simp [j],?_⟩
  filter_upwards [u,d] with x e t using by simpa [sign,e] using t.2.2

end QINilpotent.PaperII.Phase
