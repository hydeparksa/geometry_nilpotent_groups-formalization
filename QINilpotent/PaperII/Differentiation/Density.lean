module

public import QINilpotent.PaperII.Shared.Haar
public import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! Paper II §2, differentiation. Fixed dilations give the doubling
property of Haar measure. At a density point, every neighbourhood
in the rescaled group meets the rescaled set at all small scales. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter Metric Topology Set NNReal

variable {G : Type*} [Group G] [MetricSpace G] (D : Dilations G)

def fills (S : Set G) (x : G) : Prop :=
  ∀ y : G, ∀ U ∈ 𝓝 y, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ z ∈ U, x * D.δ r z ∈ S

variable [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [IsHaarMeasure μ]

include D in
theorem haar_doubling : IsUnifLocDoublingMeasure μ := by
  let A := D.δ 2
  have pos : (0 : ℝ) < 2 := by norm_num
  let ν := μ.map A.symm
  have : IsHaarMeasure ν := A.symm.isHaarMeasure_map μ
    (D.symm_continuous pos) (D.continuous pos)
  have heq := isMulLeftInvariant_eq_smul_of_regular ν μ
  refine ⟨haarScalarFactor ν μ,Eventually.of_forall fun r x => ?_⟩
  have eq : μ (closedBall x (2*r)) = ν (closedBall x r) := by
    unfold ν
    rw [Measure.map_apply (D.symm_continuous pos).measurable measurableSet_closedBall,
      ← measure_preimage_mul μ (x * (A x)⁻¹)]
    congr 1
    ext z
    change dist (x * (A x)⁻¹ * z) x ≤ 2*r ↔ dist (A.symm z) x ≤ r
    have d : dist (x * (A x)⁻¹ * z) x = 2 * dist (A.symm z) x := by
      rw [← D.scale pos]
      change _ = dist (A (A.symm z)) (A x)
      rw [A.apply_symm_apply]
      simpa [mul_assoc] using dist_mul_left (x * (A x)⁻¹) z (A x)
    rw [d,mul_le_mul_iff_right₀ pos]
  rw [eq,congrArg (fun m : Measure G => m (closedBall x r)) heq,_root_.smul_apply,
    ENNReal.smul_def,smul_eq_mul]

theorem ae_fills {S : Set G} (hs : MeasurableSet S) :
    ∀ᵐ x ∂μ, x ∈ S → fills D S x := by
  have := haar_doubling D μ
  apply (ae_restrict_iff' hs).mp
  have dense : ∀ᵐ x ∂μ.restrict S, ∀ k : ℕ, ∀ (w : ℝ → G) (δ : ℝ → ℝ),
      Tendsto δ (𝓝[>] 0) (𝓝[>] 0) →
      (∀ᶠ r in 𝓝[>] (0 : ℝ), x ∈ closedBall (w r) (k * δ r)) →
      Tendsto (fun r => μ (S ∩ closedBall (w r) (δ r)) / μ (closedBall (w r) (δ r)))
        (𝓝[>] 0) (𝓝 1) := by
    apply ae_all_iff.mpr
    intro k
    exact (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S k).mono
      (fun x hx w δ => hx w δ)
  filter_upwards [dense] with x hx
  intro y U hU
  obtain ⟨ε,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨k,hk⟩ := exists_nat_gt (dist 1 y / ε)
  have hd : Tendsto (fun r : ℝ => r*ε) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id)).mul_const ε,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr pos
  have close : ∀ᶠ r in 𝓝[>] (0 : ℝ), x ∈ closedBall (x * D.δ r y) (k * (r*ε)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp : 0 < r := hr
    have eq : dist x (x * D.δ r y) = dist 1 (D.δ r y) := by simpa using dist_mul_left x 1 (D.δ r y)
    rw [mem_closedBall,eq]
    rw [← map_one (D.δ r),D.scale hp,mul_left_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).mp hk).le hp.le
  have lim := hx k (fun r => x * D.δ r y) _ hd close
  filter_upwards [lim.eventually (lt_mem_nhds (by exact zero_lt_one)),self_mem_nhdsWithin]
    with r h hr
  have hp : 0 < r := hr
  obtain ⟨b,hb,hb'⟩ : (S ∩ closedBall (x * D.δ r y) (r*ε)).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty,ENNReal.zero_div] at h
    exact lt_irrefl _ h
  let z := (D.δ r).symm (x⁻¹*b)
  have eq : x * D.δ r z = b := by simp [z]
  refine ⟨z,sub ?_,by rwa [eq]⟩
  rw [mem_closedBall,← mul_le_mul_iff_right₀ hp,← D.scale hp,← dist_mul_left x,eq]
  exact hb'

end QINilpotent.PaperII
