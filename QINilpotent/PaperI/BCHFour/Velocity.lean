module

public import QINilpotent.PaperI.BCHFour.Dexp

/-! Inverting the logarithmic differential through the fourth term. The cubic coefficient cancels. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open ExpChart
open scoped ContDiff

variable {G L M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) (p : L →L[ℝ] M)
    (kill : ∀ a b c d f, p (e.ad a (e.ad b (e.ad c (e.ad d f)))) = 0)

include law kill

theorem inverse_dexp_four (x u : L) :
    let y := e.dexp x u
    p u = p y + (1/2 : ℝ) • p (e.ad x y) + (1/12 : ℝ) • p (e.ad x (e.ad x y)) := by
  let q := p.comp (e.ad x)
  let r := q.comp (e.ad x)
  have he := dexp_three law q (kill x) x u
  have he' := dexp_three law r (fun _ _ _ _ => kill _ _ _ _ _) x u
  simp only [q,r,ContinuousLinearMap.comp_apply,kill] at he he'
  dsimp only
  rw [dexp_four law p kill,he,he']
  module

theorem velocity_four (x y : L) (t : ℝ) :
    let z := fun s : ℝ => e.product (x,s • y)
    HasDerivAt (fun s => p (z s))
      (p y + (1/2 : ℝ) • p (e.ad (z t) y) + (1/12 : ℝ) • p (e.ad (z t) (e.ad (z t) y))) t := by
  let z := fun s : ℝ => e.product (x,s • y)
  have cd : ContDiff ℝ ∞ z := law.comp (contDiff_const.prodMk (contDiff_id.smul contDiff_const))
  have der := p.hasFDerivAt.comp_hasDerivAt t (cd.differentiable (by simp) t).hasDerivAt
  have eq : e.dexp (z t) (deriv z t) = y := dexp_product law x y t
  have inv := inverse_dexp_four law p kill (z t) (deriv z t)
  dsimp only at inv
  rw [eq] at inv
  rw [inv] at der
  exact der

end QINilpotent.PaperI.Detection
