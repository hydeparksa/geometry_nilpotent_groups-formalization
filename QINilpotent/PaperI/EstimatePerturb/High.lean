module

public import QINilpotent.PaperI.EstimatePerturb.Height

/-! Increasing height preserves a high estimate. Any strictly positive
increase converts a bounded estimate to a square estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


open Areas Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β γ : Type*}
    [MeasurableSpace L] {ν : Measure L} {P : (ℕ → Ω → ℝ) → Prop}
    {u : Family e μ} {h k : ℝ} {m : ℕ}

theorem Tested.atHeight (hu : Tested P ν m u) (hh : 0 ≤ h) :
    Tested P ν m (Areas.atHeight h u) := by
  intro K hK
  obtain ⟨b,B,hB,t⟩ := hu K hK
  refine ⟨b,B,hB,fun φ hs hc ha n => ?_⟩
  rw [atHeight_apply]
  filter_upwards [t φ hs hc ha n,Lp.coeFn_smul ((2^n:ℝ)^h)⁻¹ (u n φ)] with ω ho he
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < ((2^n:ℝ)^h)⁻¹)]
  have l : 1 ≤ (2^n:ℝ)^h := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hh
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ l)).trans ho

theorem High.atHeight (hu : High P ν u) (hh : 0 ≤ h) : High P ν (Areas.atHeight h u) := by
  obtain ⟨m,hu⟩ := hu
  exact ⟨m,hu.atHeight hh⟩

theorem High.higher (hu : High P ν (Areas.atHeight h u)) (le : h ≤ k) :
    High P ν (Areas.atHeight k u) := by
  have hh := hu.atHeight (sub_nonneg.mpr le)
  rwa [atHeight_comp,sub_add_cancel] at hh

variable [IsProbabilityMeasure μ]

theorem Tested.of_bounded (hu : Tested (BoundedSeq μ) ν m u) (hh : 0 < h) :
    Tested (Square μ) ν m (Areas.atHeight h u) := by
  have r : 0 < (2:ℝ)^(-h) := by positivity
  have s : (2:ℝ)^(-h) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hh)
  intro K hK
  obtain ⟨b,B,hB,t⟩ := hu K hK
  refine ⟨b,_,Square.of_decay (summable_geometric_of_lt_one r.le s)
    (fun n => (pow_pos r n).le) hB,fun φ hs hc ha n => ?_⟩
  rw [atHeight_apply,← Real.rpow_mul_natCast (by norm_num),mul_comm (-h),
    Real.rpow_natCast_mul (by norm_num),Real.rpow_neg (by positivity)]
  filter_upwards [t φ hs hc ha n,Lp.coeFn_smul ((2^n:ℝ)^h)⁻¹ (u n φ)] with ω ho he
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < ((2^n:ℝ)^h)⁻¹)]
  exact mul_le_mul_of_nonneg_left ho (by positivity)

theorem High.of_bounded (hu : High (BoundedSeq μ) ν u) (hh : 0 < h) :
    High (Square μ) ν (Areas.atHeight h u) := by
  obtain ⟨m,hu⟩ := hu
  exact ⟨m,hu.of_bounded hh⟩

end QINilpotent.PaperI.Estimates
