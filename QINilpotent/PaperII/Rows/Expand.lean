module

public import QINilpotent.PaperII.Rows.Linear

/-! Expand the new differential in a fixed source basis. In
each term the remaining factor is a bounded measurable test with
support inside that of the smooth test. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}
    {d : ℕ} {v : Fin (d+1) → E} {w : Fin d → E} {j : Fin d}
    {g : Fin d → E → ℝ} {ξ : E →L[ℝ] ℝ}
open Forms
variable {ι : Type*} [Fintype ι] {c : ι → E → ℝ} {q : ι → E → ℝ} {p : E → ℝ}

open Function

theorem Field.bounded_test (hy : Field Y) (ha : Bounded a)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    Bounded (fun x => a x * fderiv ℝ χ x (Y x)) ∧
      HasCompactSupport (fun x => a x * fderiv ℝ χ x (Y x)) := by
  obtain ⟨B,hB⟩ := ha.bound
  obtain ⟨C,hC⟩ := hy.bound
  obtain ⟨D,hD⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by simp))
  refine ⟨⟨ha.meas.mul (hy.meas_diff _),B*(D*C),fun x => ?_⟩,
    HasCompactSupport.of_support_subset_isCompact hs (Function.support_subset_iff'.mpr ?_)⟩
  · rw [norm_mul]
    refine mul_le_mul (hB _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hB x))
    exact ((fderiv ℝ χ x).le_opNorm _).trans (mul_le_mul (hD _) (hC _) (norm_nonneg _)
      ((norm_nonneg _).trans (hD x)))
  intro x hx
  rw [fderiv_of_notMem_tsupport ℝ hx]
  simp

noncomputable def dual (u : Basis ι ℝ E) (i : ι) := (u.coord i).toContinuousLinearMap

omit [MeasurableSpace E] [BorelSpace E] in
theorem expand (u : Basis ι ℝ E) (p : E → ℝ) (x w : E) :
    fderiv ℝ p x w = ∑ n, fderiv ℝ p x (u n) * fderiv ℝ (dual u n) x w := by
  conv_lhs => rw [← u.sum_repr w,map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [(dual u n).hasFDerivAt.fderiv,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem integral_row (u : Basis ι ℝ E) (hg : LipRows g) (ha : Bounded a)
    (hp : LipschitzWith k p) (j : Fin d) (v : Fin (d+1) → E)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    (∫ x, a x * fderiv ℝ χ x (cof (update g j p) v x) ∂μ) =
      ∑ n, ∫ x, fderiv ℝ p x (u n) *
        (a x * fderiv ℝ χ x (cof (update g j (dual u n)) v x)) ∂μ := by
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with x
    rw [cof_linear g j v (fun n => fderiv ℝ p x (u n)) (fun n => dual u n) p x
      (expand u p x),map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_left_comm]
  intro n _
  obtain ⟨b,t⟩ := ((hg.update j (dual u n).lipschitzWith).field v).bounded_test ha hc hs
  exact (derivative_bound hp _).mul_int (b.integrable t)

theorem limit_row (hg : LipRows g) (ha : Bounded a) {p : E → ℝ} {q : ℕ → E → ℝ}
    (hq : ∀ n, LipschitzWith k (q n)) (hp : LipschitzWith k p)
    (lim : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (p x)))
    (law : ∀ n, Equation μ a (update g j (q n))) : Equation μ a (update g j p) := by
  intro v χ hc hs
  let u := finBasis ℝ E
  let F (p : E → ℝ) := ∫ x, a x * fderiv ℝ χ x (cof (update g j p) v x) ∂μ
  have t : Tendsto (fun n => F (q n)) atTop (𝓝 (F p)) := by
    unfold F
    simp_rw [integral_row u hg ha (hq _) j v hc hs,integral_row u hg ha hp j v hc hs]
    refine tendsto_finsetSum _ fun i _ => ?_
    obtain ⟨b,t⟩ := ((hg.update j (dual u i).lipschitzWith).field v).bounded_test ha hc hs
    exact grad_limit hq hp lim b t (u i)
  have z (n) : F (q n) = 0 := law n v χ hc hs
  simp_rw [z] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

end QINilpotent.PaperII.Leaf
