module

public import QINilpotent.Common.DexpThree

/-! The Baker–Campbell–Hausdorff law through weight three.
Write z(t) = log(exp x exp(t y)). After applying an arbitrary linear
projection killing brackets of length four, its velocity is quadratic
in t. The lower projections are the two preceding steps of the proof. -/
@[expose] public section
namespace QINilpotent.ExpChart
open scoped ContDiff

variable {G L M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) (p : L →L[ℝ] M)

omit [IsTopologicalGroup G] in
theorem product_zero (e : ExpChart G L) (x : L) : e.product (x,0) = x := by
  simp [product,e.zero]

include law in
theorem product_velocity (kill : ∀ a b c d, p (e.ad a (e.ad b (e.ad c d))) = 0)
    (x y : L) (t : ℝ) :
    let z := fun s : ℝ => e.product (x,s • y)
    HasDerivAt (fun s => p (z s))
      (p y + (1/2 : ℝ) • p (e.ad (z t) y) + (1/12 : ℝ) • p (e.ad (z t) (e.ad (z t) y))) t := by
  let z := fun s : ℝ => e.product (x,s • y)
  have cd : ContDiff ℝ ∞ z := law.comp (contDiff_const.prodMk (contDiff_id.smul contDiff_const))
  have der := p.hasFDerivAt.comp_hasDerivAt t (cd.differentiable (by simp) t).hasDerivAt
  have eq : e.dexp (z t) (deriv z t) = y := dexp_product law x y t
  have inv := inverse_dexp_three law p kill (z t) (deriv z t)
  dsimp only at inv
  rw [eq] at inv
  rw [inv] at der
  exact der

include law in
theorem product_one (kill : ∀ a b, p (e.ad a b) = 0) (x y : L) (t : ℝ) :
    p (e.product (x,t • y)) = p x + t • p y := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => p (e.product (x,r • y))) (p y) s := by
    simpa only [kill,smul_zero,add_zero] using
      product_velocity law p (fun _ _ _ _ => kill _ _) x y s
  simpa only [zero_smul,product_zero] using primitive_constant hd t

include law in
theorem product_two (kill : ∀ a b c, p (e.ad a (e.ad b c)) = 0) (x y : L) (t : ℝ) :
    p (e.product (x,t • y)) = p x + t • (p y + (1/2 : ℝ) • p (e.ad x y)) := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => p (e.product (x,r • y)))
      (p y + (1/2 : ℝ) • p (e.ad x y)) s := by
    have eq := product_one law (p.comp (e.ad y)) (fun _ _ => kill _ _ _) x y s
    simp only [ContinuousLinearMap.comp_apply,ad_self law,map_zero,smul_zero,add_zero] at eq
    have h := product_velocity law p (fun _ _ _ _ => kill _ _ _) x y s
    dsimp only at h
    rw [kill,smul_zero,add_zero,ad_skew law _ y,map_neg,eq,← map_neg,← ad_skew law x y] at h
    exact h
  simpa only [zero_smul,product_zero] using primitive_constant hd t

variable (kill : ∀ a b c d, p (e.ad a (e.ad b (e.ad c d))) = 0)

include law kill in
theorem product_bracket (x y : L) (t : ℝ) :
    p (e.ad (e.product (x,t • y)) y) =
      p (e.ad x y) - (t/2) • p (e.ad y (e.ad x y)) := by
  have eq := product_two law (p.comp (e.ad y)) (fun _ _ _ => kill _ _ _ _) x y t
  simp only [ContinuousLinearMap.comp_apply,ad_self law,map_zero,zero_add] at eq
  rw [ad_skew law _ y,map_neg,eq,ad_skew law y x,map_neg]
  module

include law kill in
theorem product_double_bracket (x y : L) (t : ℝ) :
    let z := e.product (x,t • y)
    p (e.ad z (e.ad z y)) = p (e.ad x (e.ad x y)) + t • p (e.ad y (e.ad x y)) := by
  let z := e.product (x,t • y)
  have eq := product_one law ((p.comp (e.ad z)).comp (e.ad y))
    (fun _ _ => kill _ _ _ _) x y t
  have eq' := product_one law (p.comp (e.ad (e.ad x y))) (fun a b => by
    have h := congrArg p (ad_leibniz law x y (e.ad a b))
    rw [map_add,kill,kill,add_zero] at h
    exact h.symm)
    x y t
  simp only [ContinuousLinearMap.comp_apply,ad_self law,map_zero,smul_zero,add_zero] at eq eq'
  change p (e.ad z (e.ad z y)) = _
  rw [ad_skew law z y,map_neg,map_neg]
  change p (e.ad z (e.ad y z)) = _ at eq
  rw [eq,ad_skew law y x,map_neg,map_neg,neg_neg,ad_skew law z,map_neg]
  change p (e.ad (e.ad x y) z) = _ at eq'
  rw [eq',ad_skew law (e.ad x y) x,ad_skew law (e.ad x y) y,map_neg,map_neg]
  module

include law kill in
theorem product_three (x y : L) :
    p (e.product (x,y)) = p x + p y + (1/2 : ℝ) • p (e.ad x y) +
      (1/12 : ℝ) • (p (e.ad x (e.ad x y)) - p (e.ad y (e.ad x y))) := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => p (e.product (x,r • y)))
      ((p y + (1/2 : ℝ) • p (e.ad x y) + (1/12 : ℝ) • p (e.ad x (e.ad x y))) +
        s • ((-1/6 : ℝ) • p (e.ad y (e.ad x y)))) s := by
    have h := product_velocity law p kill x y s
    dsimp only at h
    rw [product_double_bracket law p kill,product_bracket law p kill] at h
    convert h using 1
    module
  have eq := primitive_linear hd 1
  rw [zero_smul,product_zero,one_smul] at eq
  rw [eq]
  module

end QINilpotent.ExpChart
