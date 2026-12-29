module

public import QINilpotent.PaperI.AreaWeighted.Active

/-! A continuous scalar multiplier on a compact box preserves the cost. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {X ι : Type*} {B : Set X} {d u : ℝ} {f k : ℕ → X → Ω → ℝ}

theorem CostOn.multiplier [TopologicalSpace X] {x : ℕ → X → Hilbert μ}
    (h : CostOn B d x) (hB : IsCompact B) {a : X → ℝ} (ha : Continuous a) :
    CostOn B d (fun n y => a y • x n y) := by
  obtain ⟨K,hK,b⟩ := h
  obtain ⟨C,hC⟩ := hB.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨_,hK.scale (abs_nonneg C),fun n y hy =>
    ((b n y hy).smul (a y)).mono (fun p => ?_)⟩
  rw [← mul_assoc]
  have hc : |a y| ≤ |C| := (Real.norm_eq_abs _).symm.le.trans ((hC _ hy).trans (le_abs_self C))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (hK.nonneg p)) (by positivity)

theorem ScalarCost.multiplier [TopologicalSpace X] (h : ScalarCost μ B d f)
    (hB : IsCompact B) {a : X → ℝ} (ha : Continuous a) (u : ℝ) :
    ScalarCost μ B (d+u) (fun n t ω => ((2^n:ℝ)^u * a t) * f n t ω) := by
  obtain ⟨x,hx,hg⟩ := h
  refine ⟨_,(hx.multiplier hB ha).power u,fun n t ht => ?_⟩
  filter_upwards [Lp.coeFn_smul ((2^n:ℝ)^u) (a t • x n t),
    Lp.coeFn_smul (a t) (x n t),hg n t ht] with ω hr hs he
  rw [hr,Pi.smul_apply,smul_eq_mul,hs,Pi.smul_apply,smul_eq_mul,he,mul_assoc]

end QINilpotent.PaperI.Areas
