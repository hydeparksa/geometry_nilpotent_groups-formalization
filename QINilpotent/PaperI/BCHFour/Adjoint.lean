module

public import QINilpotent.Common.BCHThree

/-! The adjoint polynomial read in a component vanishing on brackets of length five. -/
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

theorem ad_four (x y : L) (t : ℝ) :
    p (e.Ad (e.exp (t • x)) y) =
      p y + t • p (e.ad x y) + (t^2/2) • p (e.ad x (e.ad x y)) +
        (t^3/6) • p (e.ad x (e.ad x (e.ad x y))) := by
  let f (s : ℝ) := e.Ad (e.exp (s • x)) y
  have der (s : ℝ) : HasDerivAt (fun r => p (f r))
      (p (e.ad x y) + s • p (e.ad x (e.ad x y)) +
        s^2 • ((1/2 : ℝ) • p (e.ad x (e.ad x (e.ad x y))))) s := by
    have hh := p.hasFDerivAt.comp_hasDerivAt s (Ad_deriv law x y s)
    have he := Ad_three law (p.comp (e.ad x)) (kill x) x y s
    simp only [ContinuousLinearMap.comp_apply] at he
    rw [he] at hh
    rw [smul_smul,show s^2*(1/2 : ℝ) = s^2/2 by ring]
    exact hh
  have he := primitive_quadratic der t
  have ho : f 0 = y := by simp [f,e.zero,e.Ad_one]
  rw [ho] at he
  change p (f t) = _
  rw [he]
  module

end QINilpotent.PaperI.Detection
