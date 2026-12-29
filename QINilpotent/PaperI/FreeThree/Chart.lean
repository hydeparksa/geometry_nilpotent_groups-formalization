module

public import QINilpotent.PaperI.FreeThree.Product
public import QINilpotent.Common.Lower

/-! The truncated exponential product defines a topological group.
The derivative of conjugation recovers the prescribed bracket. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module
open scoped ContDiff

namespace Three
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (B : Three L)

structure Point (B : Three L) where
  log : L

instance topology : TopologicalSpace B.Point := TopologicalSpace.induced Point.log inferInstance

def coord : L ≃ₜ B.Point where
  toFun := Point.mk
  invFun := Point.log
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_id
  continuous_invFun := continuous_induced_dom

noncomputable instance group : Group B.Point where
  one := ⟨0⟩
  mul x y := ⟨B.prod x.log y.log⟩
  inv x := ⟨-x.log⟩
  mul_assoc x y z := congrArg Point.mk (B.assoc x.log y.log z.log)
  one_mul x := congrArg Point.mk (B.left x.log)
  mul_one x := congrArg Point.mk (B.right x.log)
  inv_mul_cancel x := congrArg Point.mk (B.inv x.log)

variable [FiniteDimensional ℝ L]

theorem smooth_prod : ContDiff ℝ ∞ (fun p : L × L => B.prod p.1 p.2) := by
  let A : L →ₗ[ℝ] L →L[ℝ] L := LinearMap.toContinuousLinearMap.toLinearMap.comp B.br
  have br : ContDiff ℝ ∞ (fun p : L × L => B.br p.1 p.2) :=
    A.toContinuousLinearMap.isBoundedBilinearMap.contDiff
  exact ((contDiff_fst.add contDiff_snd).add (contDiff_const.smul br)).add
    (contDiff_const.smul ((br.comp (contDiff_fst.prodMk br)).sub (br.comp (contDiff_snd.prodMk br))))

instance topGroup : IsTopologicalGroup B.Point where
  continuous_mul := B.coord.continuous.comp (B.smooth_prod.continuous.comp
    ((B.coord.symm.continuous.comp continuous_fst).prodMk
      (B.coord.symm.continuous.comp continuous_snd)))
  continuous_inv := B.coord.continuous.comp B.coord.symm.continuous.neg

noncomputable def chart : ExpChart B.Point L where
  exp := B.coord
  zero := rfl
  line x a b := congrArg Point.mk (B.line x a b).symm
  smooth := B.smooth_prod.differentiable (by simp) _

theorem smooth : ContDiff ℝ ∞ B.chart.product := B.smooth_prod

theorem Ad (x y : L) : B.chart.Ad (B.chart.exp x) y =
    y + B.br x y + (1/2 : ℝ) • B.br x (B.br x y) := B.conjugate x y

theorem ad (x y : L) : B.chart.ad x y = B.br x y := by
  have h := ExpChart.ad_deriv_apply B.smooth x y
  simp only [B.Ad,map_smul,LinearMap.smul_apply] at h
  have t := (hasDerivAt_id' (0 : ℝ)).smul_const (B.br x y)
  have s := ((hasDerivAt_id' (0 : ℝ)).smul
    ((hasDerivAt_id' (0 : ℝ)).smul_const (B.br x (B.br x y)))).const_smul (1/2 : ℝ)
  apply h.unique
  simpa only [one_smul,zero_smul,smul_zero,zero_add,add_zero] using! (t.const_add y).add s

end Three

end QINilpotent.PaperI.Geometry.Free
