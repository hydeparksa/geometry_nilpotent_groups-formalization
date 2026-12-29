module

public import QINilpotent.PaperI.EstimateEnergy.Compression

/-! Initial cost of a compressed test on the outer ball. This power of
the radius depends on the derivative order but is independent of the
number of moment conditions. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    [MeasurableSpace L] (ν : Measure L) {b m : ℕ}

omit [MeasurableSpace L] in
theorem leftSmooth_smul (a : ℝ) (K : 𝓢(L,ℝ)) (W : 𝓢(L,ℝ) →L[ℝ] ℝ) (x : L) :
    leftSmooth C (a • K) W x = a * leftSmooth C K W x := by
  have eq : window C (a • K) x = a • window C K x := by ext; rfl
  rw [leftSmooth,eq,map_smul,smul_eq_mul]
  rfl

theorem localNorm_smul (a : ℝ) (K : 𝓢(L,ℝ)) (W : 𝓢(L,ℝ) →L[ℝ] ℝ) :
    localNorm ν (leftSmooth C (a • K) W) = |a| * localNorm ν (leftSmooth C K W) := by
  simp only [localNorm,leftSmooth_smul,mul_pow,integral_const_mul,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem localSize_apply {W : 𝓢(L,ℝ) →L[ℝ] ℝ}
    (le : ∀ K : Kernel e, UnitTest ν b m K →
      localNorm ν (leftSmooth C (asSchwartz K) W) ≤ localSize ν C b m W)
    {φ : Kernel e} (hs : Supported (closedBall 0 1) φ)
    (hc : Centred ν m φ) {E : ℝ} (hE : 0 < E) (hb : SmallTest b E φ) :
    localNorm ν (leftSmooth C (asSchwartz φ) W) ≤ E * localSize ν C b m W := by
  have h := le _ ⟨hs.smul E⁻¹,hb.scale hE,hc.smul ν E⁻¹⟩
  rw [asSchwartz_smul,localNorm_smul,abs_of_pos (inv_pos.mpr hE)] at h
  exact (inv_mul_le_iff₀ hE).mp h

variable [BorelSpace L] [IsAddHaarMeasure ν]
    (A : GradedScale e) {q α : ℝ} {hq : 1 < q}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Raw L Ω}

theorem outer_bound (ha : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ hr : 0 < R,
      ∀ᵐ ω ∂μ, ∀ m n : ℕ, ∀ K : Kernel e, UnitTest ν b m K →
        localNorm ν (leftSmooth C (A.push (inv_pos.mpr hr) (asSchwartz K)) (W n ω)) ≤
          R^d * localSize ν C b m (W n ω) := by
  obtain ⟨b₀,_,_,growth⟩ := localSize_growth ν C ha scale order
  refine ⟨b₀,fun b hb => ?_⟩
  obtain ⟨d,h⟩ := compress A ν (isCompact_closedBall (0 : L) 1) b
  refine ⟨d,?_⟩
  filter_upwards [h] with R hR hr
  filter_upwards [growth] with ω hω m n K ht
  obtain ⟨_,hg⟩ := hω
  obtain ⟨ψ,eq,hs,hc,small⟩ := hR hr ht.support ht.centred ht.size
  rw [← eq]
  exact localSize_apply C ν (hg b hb m n).2 hs hc (pow_pos hr _) small

end QINilpotent.PaperI.Estimates.Heat.Energy
