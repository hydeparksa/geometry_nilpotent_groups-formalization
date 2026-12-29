module

public import QINilpotent.PaperI.HullVelocity.Derivatives
public import QINilpotent.PaperI.NetBases.Regular
public import QINilpotent.PaperI.NetLimits.Output

/-! In abelian target coordinates a local bound along exponential segments gives a global word-independent Lipschitz bound by subdivision. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

variable {G L Y : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} [MetricSpace Y]

theorem subdivide {f : G → Y} {r : ℝ} (hr : 0 < r) {C : ℝ}
    (h : ∀ x t, ‖t‖ ≤ r → dist (f x) (f (x * e.exp t)) ≤ C * ‖t‖) (x y : G) :
    dist (f x) (f y) ≤ C * ‖e.exp.symm (x⁻¹*y)‖ := by
  let v := e.exp.symm (x⁻¹*y)
  obtain ⟨n,hn⟩ := exists_nat_gt (‖v‖ / r)
  have pos : 0 < (n : ℝ) := (div_nonneg (norm_nonneg v) hr.le).trans_lt hn
  let t := (n:ℝ)⁻¹ • v
  have ht : ‖t‖ ≤ r := by
    rw [show t = (n:ℝ)⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos]
    exact ((div_lt_iff₀ hr).mp hn).le
  have step (k : ℕ) : dist (f x) (f (x * e.exp t ^ k)) ≤ (k:ℝ) * (C * ‖t‖) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← mul_assoc,Nat.cast_succ,add_mul,one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (h _ _ ht))
  have endpt : x * e.exp t ^ n = y := by
    rw [e.nat_pow,show t = (n:ℝ)⁻¹ • v from rfl,smul_inv_smul₀ pos.ne',
      show v = e.exp.symm (x⁻¹*y) from rfl,e.exp.apply_symm_apply,mul_inv_cancel_left]
  have hs := step n
  rw [endpt] at hs
  refine hs.trans_eq ?_
  rw [show t = (n:ℝ)⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr pos),mul_left_comm,← mul_assoc (n:ℝ),mul_inv_cancel₀ pos.ne',one_mul]

section
open Geometry

universe u
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Set G} {R : Set H} (T : Family e d B R)
variable {Ω : Type u} [TopologicalSpace Ω] (π : Ω ≃ₜ T.carrier)

variable [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (inv : (T.motion π).Invariant μ)

namespace Family

variable [FiniteDimensional ℝ M] {m : ℕ} (D : CentralFiltration d m)
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (p : M →ₗ[ℝ] U) (hz : ∀ x y, p (d.ad x y) = 0)

include D hz in
theorem regular : UniformFirst e (ordinary (T.data π inv) p) := by
  obtain ⟨C,hC,h⟩ := T.atlas.bound T.law T.out
  let A := p.toContinuousLinearMap
  refine ⟨fun ω => ?_, ‖A‖*C, mul_nonneg (norm_nonneg _) hC, fun ω =>
    subdivide T.atlas.pos ?_⟩
  · change p (T.log π 1 ω) = 0
    rw [T.log_zero,map_zero]
  · intro x t ht
    let ω' := (T.motion π).act x ω
    obtain ⟨q,hq⟩ := T.formula π ω'
    change dist (p (T.log π x ω)) (p (T.log π (x * e.exp t) ω)) ≤ _
    rw [T.log_rule,abelian_product D p hz,dist_comm,dist_eq_norm,add_sub_cancel_left,mul_assoc]
    refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (congrArg norm (hq _ ht)).trans_le (h q _ ht)

end Family
end

end QINilpotent.PaperI.Hull
