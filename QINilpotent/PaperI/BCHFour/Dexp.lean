module

public import QINilpotent.PaperI.BCHFour.Adjoint

/-! Integrating the cubic adjoint polynomial yields the left logarithmic differential. -/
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

omit law kill in
theorem primitive_cubic {f : ℝ → M} {a b c d : M}
    (h : ∀ s : ℝ, HasDerivAt f (a + s • b + s^2 • c + s^3 • d) s) (t : ℝ) :
    f t = f 0 + t • a + (t^2/2) • b + (t^3/3) • c + (t^4/4) • d := by
  let g (s : ℝ) := (s^4/4) • d
  have hd (s : ℝ) : HasDerivAt g (s^3 • d) s := by
    have hh := ((hasDerivAt_pow 4 s).div_const 4).smul_const d
    norm_num at hh
    exact hh
  have der (s : ℝ) : HasDerivAt (fun r => f r - g r) (a + s • b + s^2 • c) s := by
    simpa only [add_sub_cancel_right] using (h s).fun_sub (hd s)
  have he := primitive_quadratic der t
  rw [show g 0 = 0 by simp [g],sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

theorem dexp_four (x y : L) :
    p (e.dexp x y) = p y - (1/2 : ℝ) • p (e.ad x y) +
      (1/6 : ℝ) • p (e.ad x (e.ad x y)) -
      (1/24 : ℝ) • p (e.ad x (e.ad x (e.ad x y))) := by
  have h (s : ℝ) : HasDerivAt (fun t : ℝ => p (e.dexp (t • x) (t • y)))
      (p y + s • -p (e.ad x y) + s^2 • ((1/2 : ℝ) • p (e.ad x (e.ad x y))) +
        s^3 • ((-1/6 : ℝ) • p (e.ad x (e.ad x (e.ad x y))))) s := by
    have hd := p.hasFDerivAt.comp_hasDerivAt s (dexp_variation law x y s)
    rw [ad_four law p kill] at hd
    simp only [map_neg,neg_apply,neg_neg,Function.comp_def] at hd
    convert hd using 1
    module
  have eq := primitive_cubic h 1
  simp only [zero_smul,map_zero,one_smul] at eq
  rw [eq]
  module

end QINilpotent.PaperI.Detection
