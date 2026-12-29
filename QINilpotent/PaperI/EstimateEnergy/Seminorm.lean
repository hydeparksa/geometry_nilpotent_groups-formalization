module

public import QINilpotent.PaperI.EstimateEnergy.Smoothing

/-!
# A local seminorm for the time equation

The supremum is taken after smoothing and measuring in local L². Its
growth is allowed a sample-dependent cost without moment assumptions.
The choice of the deterministic growth rate precedes the choice of the
number of vanishing moments.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [MeasurableSpace L] (ν : Measure L) {b m : ℕ} {φ : Kernel e}

/-- Vanishing of all ordinary moments below order `m`, also after left
and right translations, with or without inversion. -/
def Centred (m : ℕ) (φ : Kernel e) : Prop :=
  ∀ (u v : L) (inv : Bool) (p : L → ℂ), Poly m p →
    (∫ x, value φ x • p (e.product (e.product (u,if inv then -x else x),v)) ∂ν) = 0

theorem Centred.cancels (h : Centred ν m φ) : Cancels ν m φ := by
  intro p hp
  simpa [ExpChart.product,e.zero] using h 0 0 false p hp

theorem Centred.smul (h : Centred ν m φ) (a : ℝ) : Centred ν m (a • φ) := by
  intro x y inv p hp
  change (∫ z, (a * value φ z) • p _ ∂ν) = 0
  simp only [mul_smul,integral_smul,h x y inv p hp,smul_zero]

structure UnitTest (b m : ℕ) (φ : Kernel e) : Prop where
  support : Supported (closedBall 0 1) φ
  size : SmallTest b 1 φ
  centred : Centred ν m φ

theorem UnitTest.zero (b m : ℕ) : UnitTest ν b m (0 : Kernel e) := by
  refine ⟨Supported.zero _,SmallTest.zero _ zero_le_one,?_⟩
  intro x y inv p hp
  simp only [show value (0 : Kernel e) = 0 from rfl, Pi.zero_apply, zero_smul,integral_zero]

/-- Local L² norm in the unit ball of exponential coordinates. -/
noncomputable def localNorm (f : L → ℝ) : ℝ :=
  Real.sqrt (∫ x in closedBall 0 1, (f x)^2 ∂ν)

variable [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)

noncomputable def localSize (b m : ℕ) (W : 𝓢(L,ℝ) →L[ℝ] ℝ) : ℝ :=
  sSup ((fun K => localNorm ν (leftSmooth C (asSchwartz K) W)) ''
    {K : Kernel e | UnitTest ν b m K})

/-- The finite bounds needed to use the supremum in both directions. -/
theorem localSize_bounds {W : 𝓢(L,ℝ) →L[ℝ] ℝ} {M : ℝ}
    (h : ∀ K : Kernel e, UnitTest ν b m K → localNorm ν (leftSmooth C (asSchwartz K) W) ≤ M) :
    localSize ν C b m W ≤ M ∧ ∀ K : Kernel e, UnitTest ν b m K →
      localNorm ν (leftSmooth C (asSchwartz K) W) ≤ localSize ν C b m W := by
  have bound : ∀ t ∈ ((fun K => localNorm ν (leftSmooth C (asSchwartz K) W)) ''
      {K : Kernel e | UnitTest ν b m K}), t ≤ M := by
    rintro _ ⟨K,hK,rfl⟩
    exact h K hK
  exact ⟨csSup_le ⟨_,0,UnitTest.zero ν b m,rfl⟩ bound,
    fun K hK => le_csSup ⟨M,fun _ => bound _⟩ ⟨K,hK,rfl⟩⟩

variable [BorelSpace L] [IsAddHaarMeasure ν]

theorem localNorm_le {f : L → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : Continuous f)
    (h : ∀ x ∈ closedBall (0 : L) 1, |f x| ≤ M) :
    localNorm ν f ≤ Real.sqrt (ν.real (closedBall 0 1)) * M := by
  have hc := isCompact_closedBall (0 : L) 1
  have le : (∫ x in closedBall 0 1, (f x)^2 ∂ν) ≤ ∫ _ in closedBall 0 1, M^2 ∂ν := by
    refine integral_mono_ae ((hf.pow 2).continuousOn.integrableOn_compact hc)
      (continuousOn_const.integrableOn_compact hc) ?_
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    exact sq_le_sq.mpr ((h x hx).trans (le_abs_self _))
  apply (Real.sqrt_le_sqrt le).trans
  rw [setIntegral_const,smul_eq_mul,Real.sqrt_mul measureReal_nonneg,Real.sqrt_sq hM]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : GradedScale e} {q α : ℝ} {hq : 1 < q} {W : Raw L Ω}

/-- Choose the evaluation order and the growth factor once. Any larger
test order is then permitted, and any number of moment conditions. -/
theorem localSize_growth (ha : 0 < α) (scale : ExactScale A hq α W)
    (order : FixedOrder μ W) :
    ∃ (d : ℕ) (D : ℝ), 1 ≤ D ∧ ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ b ≥ d, ∀ m n : ℕ,
      localSize ν C b m (W n ω) ≤ M * D^n ∧ ∀ K : Kernel e, UnitTest ν b m K →
        localNorm ν (leftSmooth C (asSchwartz K) (W n ω)) ≤ localSize ν C b m (W n ω) := by
  obtain ⟨k,ord⟩ := order
  obtain ⟨d,h⟩ := window_bound C k
  obtain ⟨D,hD,push⟩ := push_growth A hq k
  refine ⟨d,max 1 (D/α),le_max_left _ _,?_⟩
  filter_upwards [ord] with ω hω
  obtain ⟨B,hB,cost⟩ := hω 0
  let V := Real.sqrt (ν.real (closedBall (0 : L) 1))
  refine ⟨V * (B * 2^d),fun b hb m n => localSize_bounds ν C ?_⟩
  intro K hK
  have pos := zero_lt_one.trans_le hD
  have init (x : L) (hx : x ∈ closedBall (0 : L) 1) :
      |leftSmooth C (asSchwartz K) (W n ω) x| ≤ (B * 2^d) * (D/α)^n := by
    have le := cost _ _ (by positivity : 0 < D^n * 2^d)
      (push n (h K hK.support (hK.size.mono hb le_rfl) x hx))
    rw [scale 0 n ω,zero_add,abs_mul,abs_of_pos (pow_pos ha n)] at le
    unfold leftSmooth
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos ha n)]
    exact le_of_eq_of_le (mul_comm _ _) (le.trans (le_of_eq (by ring)))
  apply (localNorm_le ν (by positivity) (leftSmooth_continuous C _ _) init).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity)

end QINilpotent.PaperI.Estimates.Heat.Energy
