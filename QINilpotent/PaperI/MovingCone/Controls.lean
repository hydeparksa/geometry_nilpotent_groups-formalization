module

public import QINilpotent.PaperI.MovingCone.Scale
public import QINilpotent.PaperI.MovingFlag.Boxes

/-! Sublinear displacements stay sublinear under a uniform coarse bound. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

theorem gauge_tendsto_zero {x : ι → M} (h : Tendsto (fun j => gauge Q (x j)) l (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  intro U hU
  obtain ⟨ε,hε,u⟩ := gauge_nhds Q hU
  exact (h.eventually (gt_mem_nhds hε)).mono (fun j hj => u _ hj)

include hr in
theorem logAt_controls {x : ι → G} {y : ι → H} {A : ℝ}
    (h : ∀ j, Controls P Q A (x j) (y j))
    (hx : Tendsto (fun j => logAt P (r j) (x j)) l (𝓝 0)) :
    Tendsto (fun j => logAt Q (r j) (y j)) l (𝓝 0) := by
  have ht := ((gauge_cont P).continuousAt.tendsto.comp hx).add hr.inv_tendsto_atTop
  rw [Geometry.gauge_zero,zero_add] at ht
  have hb := ht.const_mul A
  rw [mul_zero] at hb
  apply gauge_tendsto_zero Q
  refine squeeze_zero' (.of_forall fun _ => Geometry.gauge_nonneg _ _) ?_ hb
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with j hj
  change gauge Q (logAt Q (r j) (y j)) ≤ A * (gauge P (logAt P (r j) (x j)) + (r j)⁻¹)
  have ht' := inv_pos.mpr hj
  rw [logAt,logAt,gauge_dil Q ht',gauge_dil P ht']
  exact (mul_le_mul_of_nonneg_left (h j) ht'.le).trans_eq (by unfold extent; ring)

omit [FiniteDimensional ℝ M] in
theorem projection_dil (t : ℝ) (x : M) :
    projection Q (Q.dil t x) = t • projection Q x := by
  have h : Q.project 0 (Q.dil t x) = t • Q.project 0 x := by
    apply Subtype.ext
    rw [Q.project_val,Q.pr_dil,Submodule.coe_smul_of_tower,Q.project_val]
    simp
  rw [projection,LinearMap.comp_apply,h,map_smul,LinearMap.comp_apply]

theorem projection_add (x y : H) :
    projection Q (d.exp.symm (x*y)) =
      projection Q (d.exp.symm x) + projection Q (d.exp.symm y) := by
  have ht := abelian_product D (Q.project 0) Q.ordinary.kill (d.exp.symm x) (d.exp.symm y)
  rw [ExpChart.product,d.exp.apply_symm_apply,d.exp.apply_symm_apply] at ht
  simp only [projection,LinearMap.comp_apply,ht,map_add]

theorem projection_sub (x y : H) :
    projection Q (d.exp.symm (x⁻¹ * y)) =
      projection Q (d.exp.symm y) - projection Q (d.exp.symm x) := by
  rw [projection_add,show d.exp.symm x⁻¹ = -(d.exp.symm x) by
    apply d.exp.injective
    rw [d.exp.apply_symm_apply,d.neg,d.exp.apply_symm_apply],map_neg,neg_add_eq_sub]

end QINilpotent.PaperI.Moving
