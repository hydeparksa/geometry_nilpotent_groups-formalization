module

public import QINilpotent.PaperI.BCHFour.Velocity

/-! The single bracket in the velocity, and the Jacobi identity needed for the double bracket. -/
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

theorem bracket_four (x y : L) (t : ℝ) :
    p (e.ad (e.product (x,t • y)) y) =
      p (e.ad x y) - (t/2) • p (e.ad y (e.ad x y)) -
      (t/12) • p (e.ad y (e.ad x (e.ad x y))) +
      (t^2/12) • p (e.ad y (e.ad y (e.ad x y))) := by
  have he := product_three law (p.comp (e.ad y)) (kill y) x (t • y)
  simp only [ContinuousLinearMap.comp_apply,map_smul,smul_apply,ad_self law,map_zero,
    smul_zero,add_zero] at he
  rw [ad_skew law _ y,map_neg,he,ad_skew law y x,map_neg]
  module

theorem pair_three (x y a b c : L) : p (e.ad (e.ad x y) (e.ad a (e.ad b c))) = 0 := by
  have he := congrArg p (ad_leibniz law x y (e.ad a (e.ad b c)))
  rw [map_add,kill,kill,add_zero] at he
  exact he.symm

theorem vanish_mixed (x y : L) (t : ℝ) :
    p (e.ad (e.ad x y) (e.ad (e.product (x,t • y)) y)) = 0 := by
  have he := product_bracket law (p.comp (e.ad (e.ad x y)))
    (fun _ _ _ _ => pair_three law p kill _ _ _ _ _) x y t
  simpa only [ContinuousLinearMap.comp_apply,ad_self law,map_zero,
    pair_three law p kill,smul_zero,sub_zero] using he

end QINilpotent.PaperI.Detection
