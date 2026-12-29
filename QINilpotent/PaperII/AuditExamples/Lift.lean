module

public import QINilpotent.PaperII.AuditExamples.Generators

/-! The linear extension of a map on the horizontal generators preserves all Lie brackets. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}
    (C : CentralFiltration d 3) (f : Plane →ₗ[ℝ] M)

noncomputable def lift (d : ExpChart H M) (f : Plane →ₗ[ℝ] M) : L Plane →ₗ[ℝ] M where
  toFun x := f x.1 + x.2.1 • generator d f + d.ad (f x.2.2) (generator d f)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul,add_apply]
    abel
  map_smul' t x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_apply,smul_eq_mul,smul_add,
      RingHom.id_apply,smul_smul]

theorem lift_incl (x : Plane) : lift d f (incl Plane x) = f x := by simp [lift,incl]

include C

theorem central_rev (x y : M) : d.ad (d.ad x (generator d f)) y = 0 := by
  rw [ExpChart.ad_skew C.smooth,central C,neg_zero]

theorem lift_bracket (x y : L Plane) :
    lift d f ((e full).ad x y) = d.ad (lift d f x) (lift d f y) := by
  rw [ad]
  simp only [lift,bracket,LinearMap.coe_mk,AddHom.coe_mk,full,LinearMap.id_apply,
    map_zero,zero_add,map_add,add_apply,map_smul,smul_apply,map_sub,sub_apply,
    central C f,central_rev C f,smul_neg,smul_zero,add_zero,ExpChart.ad_self C.smooth,
    area_bracket C f,ExpChart.ad_skew C.smooth (generator d f) (f y.1)]
  abel

variable [FiniteDimensional ℝ M]

theorem lift_product (x y : L Plane) :
    lift d f ((e full).product (x,y)) = d.product (lift d f x,lift d f y) := by
  let R := free_layers.central
  have stable : (R.pairChart C).closedUnder (lift d f).graph := by
    rintro ⟨x,u⟩ hu ⟨y,v⟩ hv
    change u = lift d f x at hu
    change v = lift d f y at hv
    rw [R.pair_ad]
    change d.ad u v = lift d f ((e full).ad x y)
    rw [hu,hv,lift_bracket C]
  exact ((R.pair C).product_mem stable (x := (x,lift d f x)) (y := (y,lift d f y))
    rfl rfl : d.product (lift d f x,lift d f y) = lift d f ((e full).product (x,y))).symm

end QINilpotent.PaperII.Audit.Examples
