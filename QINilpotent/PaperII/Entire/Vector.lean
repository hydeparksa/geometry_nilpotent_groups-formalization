module

public import QINilpotent.PaperII.Entire.Liouville

/-! Apply the scalar result to the complex functional with
a given real part. Consequently the increments of the horizontal
projection are independent of the starting point in the plane. -/
@[expose] public section
namespace QINilpotent.PaperII.EntirePlane
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open Phase

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : V →L[ℝ] V} {u : ℂ → V} {s : Set ℂ} {x y : ℂ} {ι : Type*}
variable {f : ℂ → ℂ} {k : ℝ≥0} {φ : ContDiffBump (0 : ℂ)}

theorem vector [FiniteDimensional ℝ V] (l : LipschitzWith k u) (j : ∀ v, J (J v) = -v)
    (d : ∀ᵐ x, fderiv ℝ u x I = J (fderiv ℝ u x 1)) (x y : ℂ) :
    u (x+y) - u x = u y - u 0 := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro ξ
  let L := Plane.project J ξ
  have t : ∀ᵐ z, fderiv ℝ (L ∘ u) z I = I * fderiv ℝ (L ∘ u) z 1 := by
    filter_upwards [d,l.ae_differentiableAt] with z h r
    rw [fderiv_comp _ L.differentiableAt r,ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h,Plane.rotate j]
  have z := liouville (L.lipschitzWith.comp l) t x y
  simpa only [map_sub,Function.comp_apply,L,sub_re,Plane.real] using congrArg Complex.re z

variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    {g : ℂ → G} {l : ℝ≥0}

theorem plane (H : Stratified e D i c) (a : LipschitzWith k g) (b : AntilipschitzWith l g)
    (j : ∀ v, J (J v) = -v) (h : Alternatives J (H.horizontal.p ∘ g)) (x y : ℂ) :
    H.horizontal.p (g (x+y)) - H.horizontal.p (g x) =
    H.horizontal.p (g y) - H.horizontal.p (g 0) := by
  obtain ⟨_,r,t⟩ := fixed H a b j h
  obtain ⟨_,m⟩ := H.horizontal.proj_lip
  exact vector (m.comp a) r t x y

end QINilpotent.PaperII.EntirePlane
