module

public import QINilpotent.PaperII.Carnot.Horizontal
public import QINilpotent.PaperII.Shared.CoordinateQuotients

/-! Paper II §2, red:contact and red:shift. Construct the map to
the first three coordinates. We store the third layer in the ambient
algebra and the second as its action on the horizontal space. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)

noncomputable def tensor : Triple V L := ExpChart.triple H.smooth i

theorem tensor_eval (a b d : V) : H.tensor.T a b d = e.ad (i a) (e.ad (i b) (i d)) := rfl

variable [FiniteDimensional ℝ V]

noncomputable def second : L →ₗ[ℝ] V →L[ℝ] L where
  toFun x := (e.ad.flip (H.layer 1 x)).comp i.toContinuousLinearMap
  map_add' x y := by
    ext v
    change e.ad (i v) (H.layer 1 (x+y)) = e.ad (i v) (H.layer 1 x) + e.ad (i v) (H.layer 1 y)
    rw [map_add,map_add]
  map_smul' r x := by
    ext v
    change e.ad (i v) (H.layer 1 (r • x)) = r • e.ad (i v) (H.layer 1 x)
    rw [map_smul,map_smul]

theorem second_eval (x : L) (v : V) : H.second x v = e.ad (i v) (H.layer 1 x) := rfl

theorem second_scale {r : ℝ} (hr : 0 < r) (x : L) :
    H.second (D.linear e r x) = (r^2) • H.second x := by
  ext v
  rw [smul_apply,H.second_eval,H.second_eval,H.layer_scale _ hr,map_smul]

variable [FiniteDimensional ℝ L]

theorem second_product (x y : L) :
    H.second (e.product (x,y)) = H.second x + H.second y +
      (1/2 : ℝ) • cross H.tensor (H.first x) (H.first y) := by
  ext v
  simp only [add_apply,smul_apply,H.second_eval,cross_eval,H.tensor_eval,H.incl_first,
    H.layer_product_one,map_add,map_smul]

theorem third_product (x y : L) :
    H.layer 2 (e.product (x,y)) =
      H.layer 2 x + H.layer 2 y + (1/2 : ℝ) • (H.second y (H.first x) - H.second x (H.first y)) +
      (1/12 : ℝ) • cross H.tensor (H.first x) (H.first y) (H.first x - H.first y) := by
  rw [H.layer_product_two,cross_eval,H.tensor_eval,H.second_eval,H.second_eval,map_sub i,
    H.incl_first,H.incl_first,ExpChart.ad_skew H.smooth (H.layer 1 x),← sub_eq_add_neg]

theorem coordinates_product (x y : L) :
    (H.first (e.product (x,y)),H.second (e.product (x,y)),H.layer 2 (e.product (x,y))) =
      bch H.tensor (H.first x,H.second x,H.layer 2 x) (H.first y,H.second y,H.layer 2 y) :=
  Prod.ext (H.first_product _ _) (Prod.ext (H.second_product _ _) (H.third_product _ _))

noncomputable def truncation : Truncation H.horizontal H.tensor where
  w x := H.second (e.exp.symm x)
  z x := H.layer 2 (e.exp.symm x)
  cw := H.second.continuous_of_finiteDimensional.comp e.exp.symm.continuous
  cz := (H.layer 2).continuous_of_finiteDimensional.comp e.exp.symm.continuous
  scale₂ _ hr x := by rw [log_scale hr,H.second_scale hr]
  scale₃ _ hr x := by rw [log_scale hr,H.layer_scale _ hr]
  product x y := by
    simpa only [ExpChart.product,e.exp.apply_symm_apply] using!
      H.coordinates_product (e.exp.symm x) (e.exp.symm y)

end QINilpotent.PaperII.Stratified
