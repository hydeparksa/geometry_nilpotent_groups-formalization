module

public import QINilpotent.PaperII.Primitive.Curl

/-! Convolution turns the weak equation into symmetry of
the ordinary derivative. Integrate the smoothed form on the
whole plane, normalising its primitive at the origin. -/
@[expose] public section
namespace QINilpotent.PaperII.Primitive
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane

variable {p q f g h : ℂ → ℂ} {a b χ : ℂ → ℝ} {x y z u v : ℂ} {s : Set ℂ}
    {A : ℂ → ℂ →L[ℝ] ℂ} {φ : ContDiffBump (0 : ℂ)} {r t : ℝ} {k l : ℝ≥0}
open ContinuousLinearMap
open scoped Convolution

abbrev Fibre := ℂ →L[ℝ] ℂ

theorem eval_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → ℂ →L[ℝ] E} (g : Integrable f) (u : ℂ) : Integrable (fun r => f r u) := by
  have t := (apply ℝ E u).integrable_comp g
  exact t

theorem symmetry (l : LocallyIntegrable A volume) (k : CurlFree A)
    (φ : ContDiffBump (0 : ℂ)) (x y z : ℂ) :
    fderiv ℝ (Leaf.avg volume φ A) x y z = fderiv ℝ (Leaf.avg volume φ A) x z y := by
  let η := φ.normed (volume : Measure ℂ)
  have c : ContDiff ℝ ∞ η := φ.contDiff_normed
  have b : HasCompactSupport η := φ.hasCompactSupport_normed
  let L := (lsmul ℝ (E := Fibre) ℝ).flip
  have d := b.hasFDerivAt_convolution_right L l (c.of_le (by simp)) x
  have a : Leaf.avg volume φ A = A ⋆[L, volume] η := (convolution_flip _).symm
  let Q (t : ℂ) := precompR ℂ L (A t) (fderiv ℝ η (x-t))
  have g' := HasCompactSupport.convolutionExists_right (𝕜 := ℝ) (E := Fibre)
    (E' := ℂ →L[ℝ] ℝ) (F := ℂ →L[ℝ] Fibre)
    (precompR ℂ L) (b.fderiv ℝ) l (c.continuous_fderiv (by simp)) x
  have g : Integrable Q := g'
  have t (u) : Integrable (fun r => Q r u) := eval_int g u
  have f (u v) : Integrable (fun r => Q r u v) := eval_int (t u) v
  rw [a,d.fderiv]
  apply symmetric
  change (∫ t, Q t) I 1 = (∫ t, Q t) 1 I
  rw [integral_apply g,integral_apply (t I),integral_apply g,integral_apply (t 1),
    ← sub_eq_zero,← integral_sub (f I 1) (f 1 I)]
  have w := k (fun y => η (x-y)) (c.comp (contDiff_const.sub contDiff_id))
    (b.comp_homeomorph (Homeomorph.subLeft x))
  rw [← neg_eq_zero,← integral_neg]
  refine Eq.trans (integral_congr_ae ?_) w
  filter_upwards with r
  have b' : HasFDerivAt (fun y => x-y) (-ContinuousLinearMap.id ℝ ℂ) r :=
    (hasFDerivAt_id r).const_sub x
  have e := (c.differentiable (by simp) _).hasFDerivAt.comp r b'
  simp only [Function.comp_def] at e
  rw [e.fderiv]
  change -(fderiv ℝ η (x-r) I • A r 1 - fderiv ℝ η (x-r) 1 • A r I) =
    fderiv ℝ η (x-r) (-I) • A r 1 - fderiv ℝ η (x-r) (-1) • A r I
  rw [map_neg,map_neg,neg_smul,neg_smul]
  abel

theorem normalise (l : LocallyIntegrable A volume) (k : CurlFree A) (φ : ContDiffBump (0 : ℂ)) :
    ∃ f : ℂ → ℂ, f 0 = 0 ∧ ∀ x, HasFDerivAt f (Leaf.avg volume φ A x) x := by
  have d : ContDiff ℝ ∞ (Leaf.avg volume φ A) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed l
  obtain ⟨f,t⟩ := (convex_univ (𝕜 := ℝ) (E := ℂ)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (d.differentiable (by simp)).differentiableOn (fun x _ => symmetry l k φ x)
  exact ⟨fun x => f x - f 0,sub_self _,fun x => (t x (mem_univ _)).sub_const _⟩

end QINilpotent.PaperII.Primitive
