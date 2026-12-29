module

public import QINilpotent.PaperI.EstimateRapid.Dense
public import QINilpotent.PaperI.EstimateField.Recover

/-! Random tempered distributions. The topology on Schwartz space gives a
simultaneous estimate on all tests once the weak pairings have a common
majorant with separate exceptional sets. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L} {P : (ℕ → Ω → ℝ) → Prop}
    {m : ℕ} {u : Family e μ}

/-- A pointwise realisation of a sequence of random distributions. -/
abbrev Raw (L Ω : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :=
  ℕ → Ω → 𝓢(L, ℝ) →L[ℝ] ℝ

def Realised (u : Family e μ) (W : Raw L Ω) : Prop :=
  ∀ n φ, ∀ᵐ ω ∂μ, u n φ ω = W n ω (asSchwartz φ)

def RawTested (e : ExpChart G L) (μ : Measure Ω) (P : (ℕ → Ω → ℝ) → Prop)
    (ν : Measure L) (m : ℕ) (W : Raw L Ω) : Prop :=
  ∀ K : Set L, IsCompact K → ∃ b : ℕ, ∃ B, P B ∧
    ∀ᵐ ω ∂μ, ∀ n φ, Supported K (φ : Kernel e) → Cancels ν m φ →
      SmallTest b 1 φ → |W n ω (asSchwartz φ)| ≤ B n ω

def RawHigh (e : ExpChart G L) (μ : Measure Ω) (P : (ℕ → Ω → ℝ) → Prop)
    (ν : Measure L) (W : Raw L Ω) : Prop :=
  ∃ m : ℕ, RawTested e μ P ν m W

variable {W : Raw L Ω}

theorem Tested.raw [FiniteDimensional ℝ L] (t : Tested P ν m u) (h : Realised u W) :
    RawTested e μ P ν m W := by
  intro K hK
  obtain ⟨b,B,hB,f⟩ := t K hK
  let S := {φ : Kernel e | Supported K φ ∧ Cancels ν m φ ∧ SmallTest b 1 φ}
  obtain ⟨T,ct,ts,d⟩ := dense_tests hK S (fun _ hs => hs.1)
  have simul (n : ℕ) : ∀ᵐ ω ∂μ, ∀ φ ∈ T, |W n ω (asSchwartz φ)| ≤ B n ω := by
    refine (ae_ball_iff ct).mpr (fun φ hφ => ?_)
    obtain ⟨hs,hc,ha⟩ := ts hφ
    filter_upwards [h n φ, f φ hs hc ha n] with ω eq le
    rwa [eq] at le
  refine ⟨b,B,hB,?_⟩
  filter_upwards [ae_all_iff.mpr simul] with ω hω
  intro n φ hs hc ha
  obtain ⟨s,st,lim⟩ := d φ ⟨hs,hc,ha⟩
  exact le_of_tendsto (((W n ω).continuous.tendsto _).comp lim).abs
    (Eventually.of_forall fun j => hω n _ (st j))

theorem RawTested.weak (t : RawTested e μ P ν m W) (h : Realised u W) :
    Tested P ν m u := by
  intro K hK
  obtain ⟨b,B,hB,f⟩ := t K hK
  refine ⟨b,B,hB,fun φ hs hc ha n => ?_⟩
  filter_upwards [h n φ, f] with ω eq le
  rw [eq]
  exact le n φ hs hc ha

theorem High.raw [FiniteDimensional ℝ L] (t : High P ν u) (h : Realised u W) :
    RawHigh e μ P ν W := by
  obtain ⟨m,hm⟩ := t
  exact ⟨m,hm.raw h⟩

theorem RawHigh.weak (t : RawHigh e μ P ν W) (h : Realised u W) : High P ν u := by
  obtain ⟨m,hm⟩ := t
  exact ⟨m,hm.weak h⟩

theorem RawTested.bound (h : RawTested e μ P ν m W) {K : Set L} (hK : IsCompact K) :
    ∃ b : ℕ, ∃ B, P B ∧ ∀ᵐ ω ∂μ, ∀ n φ, Supported K (φ : Kernel e) → Cancels ν m φ →
      ∀ a : ℝ, 0 < a → SmallTest b a φ → |W n ω (asSchwartz φ)| ≤ a * B n ω := by
  obtain ⟨b,B,hB,f⟩ := h K hK
  refine ⟨b,B,hB,?_⟩
  filter_upwards [f] with ω hω
  intro n φ hs hc a ha k
  have hh := hω n _ (hs.smul a⁻¹) (hc.smul a⁻¹) (k.scale ha)
  rw [asSchwartz_smul,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ha)] at hh
  exact (inv_mul_le_iff₀ ha).mp hh

end QINilpotent.PaperI.Estimates
