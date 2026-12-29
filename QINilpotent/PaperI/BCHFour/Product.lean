module

public import QINilpotent.PaperI.BCHFour.Second

/-! The projected Baker–Campbell–Hausdorff law through bracket length four. -/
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

theorem product_four (x y : L) :
    p (e.product (x,y)) = p x + p y + (1/2 : ℝ) • p (e.ad x y) +
      (1/12 : ℝ) • (p (e.ad x (e.ad x y)) - p (e.ad y (e.ad x y))) -
      (1/24 : ℝ) • p (e.ad y (e.ad x (e.ad x y))) := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => p (e.product (x,r • y)))
      ((p y + (1/2 : ℝ) • p (e.ad x y) + (1/12 : ℝ) • p (e.ad x (e.ad x y))) +
        s • ((-1/6 : ℝ) • p (e.ad y (e.ad x y)) -
          (1/12 : ℝ) • p (e.ad y (e.ad x (e.ad x y))))) s := by
    have h := velocity_four law p kill x y s
    dsimp only at h
    rw [double_four law p kill,bracket_four law p kill] at h
    convert h using 1
    module
  have eq := primitive_linear hd 1
  rw [zero_smul,product_zero,one_smul] at eq
  rw [eq]
  module

end QINilpotent.PaperI.Detection
