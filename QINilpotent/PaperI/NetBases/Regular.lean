module

public import QINilpotent.PaperI.NetLift.Theorem
public import QINilpotent.PaperI.RelatorGrowth.Theorem

/-! The projected original maps in exponential coordinates. Small changes of parameters are measured by relative logarithms. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω A T Y : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {a : ExpChart A T}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} (P : CentralFiltration a n)
    {p : Ω → A → Y}

structure UniformFirst (a : ExpChart A T) (p : Ω → A → Y) : Prop where
  one : ∀ ω, p ω 1 = 0
  modulus : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω x y, dist (p ω x) (p ω y) ≤ C * ‖a.exp.symm (x⁻¹*y)‖

include P in
theorem controlled_product : Controlled (fun _ : Ω => a.product) := by
  obtain ⟨X⟩ := split_exists P
  exact controlled_polynomial (Cocycle.product_poly X)

include P in
omit [NormedSpace ℝ Y] in
theorem UniformFirst.control (h : UniformFirst a p) :
    Controlled (fun ω x => p ω (a.exp x)) := by
  obtain ⟨C,hC,c⟩ := h.modulus
  refine ⟨⟨2,by decide,?_⟩,fun k => ?_⟩
  · filter_upwards [eventually_ge_atTop C] with R hR ω x hx
    have hh := c ω 1 (a.exp x)
    rw [h.one,dist_zero_left,inv_one,one_mul,a.exp.symm_apply_apply] at hh
    rw [sq]
    exact hh.trans (mul_le_mul hR hx (norm_nonneg _) (hC.trans hR))
  · obtain ⟨d,t⟩ := (controlled_product (Ω := Unit) P).change (k+1)
    refine ⟨d,?_⟩
    filter_upwards [t,eventually_ge_atTop C,eventually_gt_atTop (0:ℝ)] with R m hR hr ω x y hx hy hd
    have hm := m () (-x,y) (-x,x) (by simp [Prod.norm_def,hx,hy]) (by simp [Prod.norm_def,hx])
      (by simpa only [Prod.dist_eq,dist_self,dist_comm y x,max_eq_right dist_nonneg] using hd)
    have ho : a.exp.symm 1 = 0 := by rw [← a.zero,a.exp.symm_apply_apply]
    simp only [ExpChart.product,a.neg,inv_mul_cancel,ho,dist_zero_right] at hm
    exact (c ω _ _).trans ((mul_le_mul hR hm (norm_nonneg _) hr.le).trans_eq
      (by simpa only [pow_one] using power_cancel hr k 1))

end QINilpotent.PaperI.Geometry
