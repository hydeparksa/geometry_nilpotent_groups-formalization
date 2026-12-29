module

public import QINilpotent.PaperII.Plane.Functionals

/-! In the basis given by a nonzero first derivative and
its complex rotation the second coefficient records orientation.
Every complex linear projection preserves that coefficient. -/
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

def Oriented (J : E →L[ℝ] E) (f : ℂ → E) (s : Set ℂ) : Prop :=
  ∀ᵐ x, DifferentiableAt ℝ f x ∧ fderiv ℝ f x 1 ≠ 0 ∧
    ∃ p q : ℝ, q ≠ 0 ∧
      fderiv ℝ f x I = p • fderiv ℝ f x 1 + q • J (fderiv ℝ f x 1) ∧ (x ∈ s ↔ 0 < q)

section
omit [FiniteDimensional ℝ E]

theorem projected (j : ∀ v, J (J v) = -v) (ξ : E →L[ℝ] ℝ)
    (d : DifferentiableAt ℝ f x) {p q : ℝ}
    (b : fderiv ℝ f x I = p • fderiv ℝ f x 1 + q • J (fderiv ℝ f x 1)) :
    fderiv ℝ (project J ξ ∘ f) x I =
      p • fderiv ℝ (project J ξ ∘ f) x 1 + q • (I * fderiv ℝ (project J ξ ∘ f) x 1) := by
  rw [fderiv_comp _ (project J ξ).differentiableAt d]
  simp only [ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,b,map_add,map_smul,rotate j]

theorem projected_ne (J : E →L[ℝ] E) (d : DifferentiableAt ℝ f x)
    (t : ξ (fderiv ℝ f x 1) ≠ 0) : fderiv ℝ (project J ξ ∘ f) x 1 ≠ 0 := by
  rw [fderiv_comp _ (project J ξ).differentiableAt d,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply]
  intro z
  exact t ((real J ξ _).symm.trans (congrArg Complex.re z))

theorem Oriented.regular (b : Oriented J f s) (j : ∀ v, J (J v) = -v)
    (t : Good f ξ) :
    ∀ᵐ x, DifferentiableAt ℝ (project J ξ ∘ f) x ∧ (fderiv ℝ (project J ξ ∘ f) x).det ≠ 0 ∧
      (x ∈ s ↔ 0 < (fderiv ℝ (project J ξ ∘ f) x).det) := by
  filter_upwards [b,t] with x u v
  obtain ⟨d,_,p,q,n,h,w⟩ := u
  obtain ⟨k,e⟩ := Plane.regular (projected_ne J d v) n (projected j ξ d h)
  exact ⟨(project J ξ).differentiableAt.comp _ d,k,w.trans e.symm⟩

theorem Oriented.comparison (b : Oriented J f s) (j : ∀ v, J (J v) = -v)
    (t : Good f ξ) (η : E →L[ℝ] ℝ) :
    ∀ᵐ x, DifferentiableAt ℝ (project J η ∘ f) x ∧
      Related (fderiv ℝ (project J ξ ∘ f) x) (fderiv ℝ (project J η ∘ f) x) := by
  filter_upwards [b,t] with x u v
  obtain ⟨d,_,p,q,_,h,_⟩ := u
  exact ⟨(project J η).differentiableAt.comp _ d,p,q,projected_ne J d v,
    projected j ξ d h,projected j η d h⟩
end

theorem Oriented.closed (b : Oriented J f s) (j : ∀ v, J (J v) = -v)
    (l : LocallyLipschitz f) (i : Function.Injective f) (m : MeasurableSet s) (t : Good f ξ) :
    Closed s (fun x => ξ.comp (fderiv ℝ f x)) := by
  have d := b.regular j t
  have a := admissible ((project J ξ).lipschitzWith.locallyLipschitz.comp l) m d
    (separating J i) (fun n => (project J _).lipschitzWith.locallyLipschitz.comp l)
    (fun n => b.comparison j t _)
  apply (Plane.closed (d.mono fun _ k => ⟨k.1,k.2.1⟩) a).congr
  filter_upwards [b] with x h
  rw [fderiv_comp _ (project J ξ).differentiableAt h.1,ContinuousLinearMap.fderiv]
  exact ContinuousLinearMap.ext fun v => real _ _ _

theorem all_coordinates (b : Oriented J f s) (j : ∀ v, J (J v) = -v)
    (l : LocallyLipschitz f) (i : Function.Injective f) (m : MeasurableSet s) (ξ : E →L[ℝ] ℝ) :
    Closed s (fun x => ξ.comp (fderiv ℝ f x)) := by
  obtain ⟨η,n,k⟩ := shift (f := f) (b.mono fun _ h => h.2.1) ξ
  apply ((b.closed j l i m n).sub (b.closed j l i m k)).congr
  exact ae_of_all _ fun x => ContinuousLinearMap.ext fun v => by simp

end QINilpotent.PaperII.Plane
