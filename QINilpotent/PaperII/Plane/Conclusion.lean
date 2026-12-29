module

public import QINilpotent.PaperII.Plane.Line

/-! Paper II, Lemma mult:plane. The target is any finite
dimensional real vector space with a complex structure. The
positive set is defined directly from the differential. -/
@[expose] public section
namespace QINilpotent.PaperII.Plane
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Hankel

variable {h a : ℂ → ℂ} {s : Set ℂ} {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
variable [FiniteDimensional ℝ E] {J : E →L[ℝ] E} {ξ η : E →L[ℝ] ℝ}

theorem measurable_orientation (b : Oriented J f s) (j : ∀ v, J (J v) = -v) :
    ∃ t, MeasurableSet t ∧ s =ᵐ[volume] t ∧ Oriented J f t := by
  obtain ⟨ξ,_,q⟩ := shift (f := f) (b.mono fun _ h => h.2.1) 0
  let h := project J ξ ∘ f
  let t := {x | 0 < (fderiv ℝ h x).det}
  have m : MeasurableSet t := measurableSet_lt measurable_const
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ h))
  have p : s =ᵐ[volume] t := (b.regular j q).mono fun _ d => d.2.2
  refine ⟨t,m,p,?_⟩
  filter_upwards [b,p] with x a z
  have r : x ∈ s ↔ x ∈ t := z
  simpa only [← r] using a

omit [FiniteDimensional ℝ E] in
theorem linear_form (α : Form E 1) :
    ∃ ξ : E →L[ℝ] ℝ, ∀ v, α v = ξ (v 0) := by
  refine ⟨α.toContinuousMultilinearMap.toContinuousLinearMap 0 0,fun v => ?_⟩
  rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
  have z : Function.update (0 : Fin 1 → E) 0 (v 0) = v := by
    funext j
    fin_cases j
    simp
  rw [z]
  rfl

theorem Oriented.weak (b : Oriented J f s) (j : ∀ v, J (J v) = -v)
    (l : LocallyLipschitz f) (i : Function.Injective f) (α : Form E 1) :
    Leaf.weakClosed volume (fun x => flag s x •
      α.compContinuousLinearMap (fderiv ℝ f x)) := by
  obtain ⟨t,m,r,d⟩ := measurable_orientation b j
  obtain ⟨ξ,w⟩ := linear_form α
  apply (all_coordinates d j l i m ξ).weak m
  filter_upwards [r] with x k v
  have z : flag s x = flag t x := by
    by_cases h : x ∈ s
    · simp [flag,h,k.mp h]
    simp [flag,h,mt k.mpr h]
  rw [z,smul_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,w]
  rfl

theorem mult_plane (j : ∀ v, J (J v) = -v) (l : LocallyLipschitz f) (i : Function.Injective f)
    (r : ∀ᵐ x, Function.Injective (fderiv ℝ f x) ∧
      J (fderiv ℝ f x 1) ∈ range (fderiv ℝ f x)) (α : Form E 1) :
    Leaf.weakClosed volume (fun x => flag (direct J f) x •
      α.compContinuousLinearMap (fderiv ℝ f x)) :=
  (oriented j r).weak j l i α

end QINilpotent.PaperII.Plane
