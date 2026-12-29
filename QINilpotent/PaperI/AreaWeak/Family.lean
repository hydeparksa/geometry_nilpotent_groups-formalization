module

public import QINilpotent.PaperI.AreaWeak.Decay

/-! Weak costs with a common majorant on each compact set of tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {d u : ℝ} {w v : Family e μ}

def WeakCost (d : ℝ) (w : Family e μ) : Prop :=
  ∀ K : Set L, IsCompact K → ∃ b : ℕ, ∃ J : ℝ≥0∞ → ℝ, ∃ M : ℕ → Hilbert μ,
    Allowance J ∧ (∀ n : ℕ, Bound (fun p => J p*(2^n:ℝ)^d) (M n)) ∧
    ∀ φ : Kernel e, Supported K φ → SmallTest b 1 φ → ∀ n : ℕ, |w n φ| ≤ M n

namespace WeakCost

theorem add (h : WeakCost d w) (j : WeakCost d v) : WeakCost d (w+v) := by
  intro K hK
  obtain ⟨b,J,M,hJ,hM,hw⟩ := h K hK
  obtain ⟨c,I,N,hI,hN,hv⟩ := j K hK
  refine ⟨max b c,_,fun n => M n + N n,hJ.add hI,fun n =>
    ((hM n).add (hN n)).mono (fun _ => by rw [add_mul]), fun φ hs ha n => ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (hw φ hs (ha.mono (le_max_left _ _) le_rfl) n)
    (hv φ hs (ha.mono (le_max_right _ _) le_rfl) n))

theorem raise (h : WeakCost u w) (hu : u ≤ d) : WeakCost d w := by
  intro K hK
  obtain ⟨b,J,M,hJ,hM,hw⟩ := h K hK
  exact ⟨b,J,M,hJ,fun n => (hM n).mono fun p =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) hu) (hJ.nonneg p),hw⟩

theorem bounded [MeasurableSpace L] (h : WeakCost d w) (ν : Measure L) :
    Tested (BoundedSeq μ) ν 0 (atHeight d w) := by
  intro K hK
  obtain ⟨b,J,M,hJ,hM,hw⟩ := h K hK
  exact ⟨b,_,dyadic_bounded hJ hM,fun φ hs _ ha n => atHeight_le (hw φ hs ha n) d⟩

theorem strict [MeasurableSpace L] [IsProbabilityMeasure μ] (h : WeakCost u w)
    (ν : Measure L) (hd : u < d) : Tested (Square μ) ν 0 (atHeight d w) := by
  intro K hK
  obtain ⟨b,J,M,hJ,hM,hw⟩ := h K hK
  exact ⟨b,_,dyadic_square hJ hM hd,fun φ hs _ ha n => atHeight_le (hw φ hs ha n) d⟩

end WeakCost

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]

noncomputable def paired (f : ℕ → G → Hilbert μ) (hf : ∀ n, Continuous (f n)) : Family e μ :=
  fun n => pair ν (f n) (hf n)

end QINilpotent.PaperI.Areas
