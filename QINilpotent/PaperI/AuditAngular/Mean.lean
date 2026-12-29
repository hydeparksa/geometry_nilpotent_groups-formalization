module

public import QINilpotent.PaperI.AuditAngular.Orbit

/-! A vector with small residual for the second derivative has small residual for every symmetric average. -/
@[expose] public section
namespace QINilpotent.PaperI.Angular
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

open Threshold Frequency Real
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {Y : L} {x y z : E}
    {p r s : ℝ}
variable [CompleteSpace E] {hS : S.Strong} {M V : Space S}

theorem approx_mean (hS : S.Strong) (d : S.HasD e Y x y) (d' : S.HasD e Y y z)
    (hp : 0 < p) (hr : 0 < r) :
    ‖mean hS e Y r x - sinc (p⁻¹*r) • x‖ ≤ p⁻¹ * ‖x + p^2 • z‖ * r := by
  let f (t : ℝ) := S.T (e.exp (t • Y)) x
  let g (t : ℝ) := 2*cos (p⁻¹*t)
  have hc : Continuous f := line_cont hS e Y x
  have hc' : Continuous (fun t => f (-t)) := hc.comp continuous_neg
  have hg : Continuous g := by unfold g; fun_prop
  have h₁ : Continuous (fun t => f t + f (-t)) := hc.add hc'
  have h₂ : Continuous (fun t => g t • x) := hg.smul continuous_const
  have eq : mean hS e Y r x - sinc (p⁻¹*r) • x =
      (2*r)⁻¹ • ∫ t : ℝ in 0..r, f t + f (-t) - g t • x := by
    rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _)
      (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg f,neg_zero,intervalIntegral.integral_symm 0 (-r),
      ← sub_eq_add_neg,intervalIntegral.integral_smul_const,smul_sub,smul_smul]
    have a := cos_average p⁻¹ hr
    rw [abs_of_pos (inv_pos.mpr hp)] at a
    exact congrArg (fun c : ℝ => mean hS e Y r x - c • x) a.symm
  have b (t : ℝ) (ht : t ∈ uIoc (0:ℝ) r) :
      ‖f t + f (-t) - g t • x‖ ≤ 2 * (p⁻¹ * ‖x + p^2 • z‖ * r) := by
    rw [uIoc_of_le hr.le] at ht
    refine (symmetric d d' hp t).trans ?_
    rw [abs_of_pos ht.1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 (by positivity)) zero_le_two
  rw [eq,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  have k := intervalIntegral.norm_integral_le_of_norm_le_const b
  rw [sub_zero,abs_of_pos hr] at k
  exact k.trans (le_of_eq (by ring))

theorem approx_coefficient (hS : S.Strong) (d : S.HasD e Y x y) (d' : S.HasD e Y y z)
    (hp : 0 < p) (hr : 0 < r) :
    |⟪x,mean hS e Y r x⟫ - sinc (p⁻¹*r) * ‖x‖^2| ≤ ‖x‖ * (p⁻¹ * ‖x + p^2 • z‖ * r) := by
  have h := (abs_real_inner_le_norm x (mean hS e Y r x - sinc (p⁻¹*r) • x)).trans
    (mul_le_mul_of_nonneg_left (approx_mean hS d d' hp hr) (norm_nonneg _))
  rwa [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at h

end QINilpotent.PaperI.Angular
