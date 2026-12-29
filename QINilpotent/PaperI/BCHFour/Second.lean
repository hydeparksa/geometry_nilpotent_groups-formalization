module

public import QINilpotent.PaperI.BCHFour.First

/-! The double bracket in the velocity through length four. -/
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

theorem double_four (x y : L) (t : ℝ) :
    let z := e.product (x,t • y)
    p (e.ad z (e.ad z y)) = p (e.ad x (e.ad x y)) + t • p (e.ad y (e.ad x y)) -
      (t/2) • p (e.ad y (e.ad x (e.ad x y))) -
      (t^2/2) • p (e.ad y (e.ad y (e.ad x y))) := by
  let z := e.product (x,t • y)
  have he := product_two law (p.comp (e.ad (e.ad z y))) (pair_three law p kill z y) x y t
  have hx := product_bracket law (p.comp (e.ad x)) (kill x) x y t
  have hy := product_bracket law (p.comp (e.ad y)) (kill y) x y t
  have hh : e.ad x (e.ad y (e.ad x y)) = e.ad y (e.ad x (e.ad x y)) := by
    rw [ad_leibniz law x y (e.ad x y),ad_self law,zero_add]
  have hz : p (e.ad (e.ad x y) (e.ad z y)) = 0 := vanish_mixed law p kill x y t
  simp only [ContinuousLinearMap.comp_apply,hh] at he hx hy
  change p (e.ad (e.ad z y) z) = _ at he
  rw [ad_skew law (e.ad z y) x,ad_skew law (e.ad z y) y,
    ad_skew law (e.ad z y) (e.ad x y),map_neg,map_neg,map_neg,hz] at he
  change p (e.ad z (e.ad z y)) = _
  rw [ad_skew law z,map_neg,he]
  unfold z
  rw [hx,hy]
  module

end QINilpotent.PaperI.Detection
