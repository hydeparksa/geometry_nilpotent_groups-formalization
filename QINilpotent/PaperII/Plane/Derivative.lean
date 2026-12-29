module

public import QINilpotent.PaperII.Plane.Group

/-! In the abelian chart the horizontal differential is
the ordinary real derivative. At Pansu points the chosen tangent
map, too, has this derivative. -/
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

def lift (h : ℂ → ℂ) (z : C) : C := Multiplicative.ofAdd (h z.toAdd)

theorem lip (l : LocallyLipschitz h) : LocallyLipschitz (lift h) := l

theorem derivative (d : DifferentiableAt ℝ f x) :
    Admissible.diff chart LinearMap.id (fun z : C => f z.toAdd) (Multiplicative.ofAdd x) =
      (fderiv ℝ f x).toLinearMap := by
  apply diff_at
  intro v
  have b : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have p := d.hasFDerivAt
  have t : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • v) := by simpa
  exact t.comp_hasDerivAt 0 b

theorem gradient_eq (d : DifferentiableAt ℝ f x) :
    gradient chart (fun z : C => f z.toAdd) (Multiplicative.ofAdd x) = fderiv ℝ f x := by
  have b := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_add x
  have t : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℂ)) := by simpa using d.hasFDerivAt
  exact (t.comp 0 b).fderiv

theorem tangent (l : LocallyLipschitz h) (d : DifferentiableAt ℝ h x)
    (p : pansuAt dilations (lift h) (Multiplicative.ofAdd x)) :
    pansu chart dilations (lift h) (Multiplicative.ofAdd x) = fderiv ℝ h x := by
  let u := fun z : C => z.toAdd
  have s : Weak.smooth chart u := contDiff_id
  have q := diff_pansu stratified (lip l) p s
  change Admissible.diff chart LinearMap.id (fun z : C => h z.toAdd) (Multiplicative.ofAdd x) =
    (gradient chart u (lift h (Multiplicative.ofAdd x))).toLinearMap.comp _ at q
  rw [derivative d] at q
  have k : gradient chart u (lift h (Multiplicative.ofAdd x)) = ContinuousLinearMap.id ℝ ℂ :=
    (gradient_eq (f := id) (x := h x) differentiableAt_id).trans fderiv_id
  rw [k] at q
  apply ContinuousLinearMap.ext
  intro v
  exact (stratified.block_incl (lip l) _ v).symm.trans (DFunLike.congr_fun q.symm v)

theorem at_tangent (l : LocallyLipschitz h) (d : ∀ᵐ x, DifferentiableAt ℝ h x) :
    ∀ᵐ x ∂vol, pansu chart dilations (lift h) x = fderiv ℝ h x.toAdd := by
  have m : ∀ᵐ x ∂vol, DifferentiableAt ℝ h x.toAdd := d
  filter_upwards [stratified.ae_pansu vol (lip l),m] with x p t using tangent l t p

end QINilpotent.PaperII.Plane
