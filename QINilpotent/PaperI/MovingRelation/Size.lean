module

public import QINilpotent.PaperI.MovingRelation.Symbol

/-! An ordinary fourth-layer element with cubic logarithmic size has extent at most a constant times the three-quarter power of the radius. -/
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

theorem fourth_extent (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r → ∀ x ∈ series C 3, ‖x‖ ≤ A * r^3 →
      gauge P x ≤ B * r^(3/4:ℝ) := by
  let f (z : ℝ × L) := P.mono 3 z.1 z.2
  have hc : Continuous f :=
    (P.poly_mono 3 (.linear (LinearMap.fst ℝ ℝ L))
      (.linear (LinearMap.snd ℝ ℝ L))).continuous
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0:L) A)).exists_bound_of_continuousOn
      ((gauge_cont P).comp hc).continuousOn
  refine ⟨|B|,abs_nonneg _,fun r hr x hx ht => ?_⟩
  let s := r^(3/4:ℝ)
  have hp := zero_lt_one.trans_le hr
  have hs : 1 ≤ s := Real.one_le_rpow hr (by norm_num)
  have ps := zero_lt_one.trans_le hs
  have pow : s^4 = r^3 := by
    rw [show s = r^(3/4:ℝ) from rfl,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_natCast r 3]
    norm_num
  have valid : ((s^4)⁻¹ • x) ∈ closedBall (0:L) A := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity),pow,mul_comm]
    exact ht
  have hz := hB (s⁻¹,(s^4)⁻¹ • x) ⟨⟨by positivity,inv_le_one_of_one_le₀ hs⟩,valid⟩
  change ‖gauge P (P.mono 3 s⁻¹ ((s^4)⁻¹ • x))‖ ≤ B at hz
  rw [← P.mono_inv (inv_ne_zero ps.ne') ((series C 3).smul_mem _ hx),inv_inv,
    smul_inv_smul₀ (pow_ne_zero 4 ps.ne'),gauge_dil P (inv_pos.mpr ps),
    Real.norm_of_nonneg (by exact mul_nonneg (inv_nonneg.mpr ps.le) (gauge_nonneg _ _)),
    inv_mul_le_iff₀ ps] at hz
  rw [mul_comm |B|]
  exact hz.trans (mul_le_mul_of_nonneg_left (le_abs_self B) ps.le)

end QINilpotent.PaperI.Moving
