module

public import QINilpotent.Common.Dexp
public import QINilpotent.Common.Quadratic

/-! Project the differential of exp onto coordinates which kill
brackets of length four. All identities are exact in the target. -/
@[expose] public section
namespace QINilpotent.ExpChart
open scoped ContDiff

variable {G L M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) (p : L →L[ℝ] M)
    (kill : ∀ a b c d, p (e.ad a (e.ad b (e.ad c d))) = 0)

include law kill in
theorem Ad_three (x y : L) (t : ℝ) :
    p (e.Ad (e.exp (t • x)) y) =
      p y + t • p (e.ad x y) + (t^2/2) • p (e.ad x (e.ad x y)) := by
  let f := fun t : ℝ => e.Ad (e.exp (t • x)) y
  have unit : f 0 = y := by simp [f,e.zero,e.Ad_one]
  have der (q : L →L[ℝ] M) (s : ℝ) :
      HasDerivAt (fun r => q (f r)) (q (e.ad x (f s))) s :=
    q.hasFDerivAt.comp_hasDerivAt s (Ad_deriv law x y s)
  let q := p.comp (e.ad x)
  let r := q.comp (e.ad x)
  have hc (s : ℝ) : r (f s) = r y := by
    have d (w : ℝ) : HasDerivAt (fun z => r (f z)) 0 w := by
      rw [← kill x x x (f w)]
      exact der r w
    simpa only [unit,smul_zero,add_zero] using primitive_constant d s
  have hb (s : ℝ) : q (f s) = q y + s • r y := by
    have d (w : ℝ) : HasDerivAt (fun z => q (f z)) (r y) w := by
      rw [← hc w]
      exact der q w
    simpa only [unit] using primitive_constant d s
  have d (s : ℝ) : HasDerivAt (fun z => p (f z)) (q y + s • r y) s := by
    rw [← hb s]
    exact der p s
  simpa only [unit] using! primitive_linear d t

include law kill in
theorem dexp_three (x y : L) :
    p (e.dexp x y) =
      p y - (1/2 : ℝ) • p (e.ad x y) + (1/6 : ℝ) • p (e.ad x (e.ad x y)) := by
  have h (s : ℝ) : HasDerivAt (fun t : ℝ => p (e.dexp (t • x) (t • y)))
      (p y + s • -p (e.ad x y) + s^2 • ((1/2 : ℝ) • p (e.ad x (e.ad x y)))) s := by
    have d := p.hasFDerivAt.comp_hasDerivAt s (dexp_variation law x y s)
    rw [Ad_three law p kill] at d
    simp only [map_neg,neg_apply,neg_neg,Function.comp_def] at d
    convert d using 1
    module
  have eq := primitive_quadratic h 1
  simp only [zero_smul,map_zero,one_smul] at eq
  rw [eq]
  module

include law kill in
theorem inverse_dexp_three (x u : L) :
    let y := e.dexp x u
    p u = p y + (1/2 : ℝ) • p (e.ad x y) + (1/12 : ℝ) • p (e.ad x (e.ad x y)) := by
  let q := p.comp (e.ad x)
  let r := q.comp (e.ad x)
  have hq : ∀ a b c d, q (e.ad a (e.ad b (e.ad c d))) = 0 :=
    fun a b c d => kill _ _ _ _
  have hr : ∀ a b c d, r (e.ad a (e.ad b (e.ad c d))) = 0 :=
    fun a b c d => kill _ _ _ _
  have eq := dexp_three law q hq x u
  have eq' := dexp_three law r hr x u
  simp only [q,r,ContinuousLinearMap.comp_apply,kill] at eq eq'
  dsimp only
  rw [dexp_three law p kill,eq,eq']
  module

end QINilpotent.ExpChart
