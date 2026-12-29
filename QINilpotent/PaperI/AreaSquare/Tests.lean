module

public import QINilpotent.PaperI.AreaSquare.Maximum

/-! Equivalence of almost-everywhere bounds and lattice bounds for compact families of tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {d u : ℝ} {w v : Family e μ}
variable {T : Submodule ℝ (Kernel e)} {K : Set L} {φ : Kernel e}

theorem abs_le_of_ae {x y : Hilbert μ} (h : ∀ᵐ ω ∂μ, |x ω| ≤ y ω) : |x| ≤ y := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [h,Lp.coeFn_abs x] with ω hb he
  exact he.le.trans hb

theorem tested_major [MeasurableSpace L] {ν : Measure L} {m : ℕ}
    (h : Tested (Square μ) ν m w) (hK : IsCompact K) :
    ∃ b : ℕ, ∃ M : ℕ → Hilbert μ, Squares M ∧ ∀ φ : Kernel e, Supported K φ →
      Cancels ν m φ → SmallTest b 1 φ → ∀ n : ℕ, |w n φ| ≤ M n := by
  obtain ⟨b,B,hB,hb⟩ := h K hK
  refine ⟨b,fun n => asVector (hB.all n),hB.congr (fun _ => (asVector_ae _).symm),
    fun ψ hs hc ht n => abs_le_of_ae ?_⟩
  filter_upwards [hb ψ hs hc ht n,asVector_ae (hB.all n)] with ω ho he
  exact ho.trans_eq he.symm

theorem tested_at [MeasurableSpace L] {ν : Measure L} {m : ℕ}
    (h : Tested (Square μ) ν m w) (hc : Cancels ν m φ) : Squares (fun n => w n φ) := by
  obtain ⟨b,B,hB,hb⟩ := h.bound (value_compact φ).isCompact
  obtain ⟨A,hA,hφ⟩ := exists_smallTest φ b
  exact (hB.scale A).of_le (fun _ => (Lp.memLp _).aestronglyMeasurable)
    fun n => (hb φ Subset.rfl hc A (by linarith) hφ n).mono fun _ hz => hz.trans (le_abs_self _)

def UniformTests (T : Submodule ℝ (Kernel e)) (w : Family e μ) : Prop :=
  ∀ K : Set L, IsCompact K → ∃ b : ℕ, ∃ M : ℕ → Hilbert μ, Squares M ∧
    ∀ φ ∈ T, Supported K φ → SmallTest b 1 φ → ∀ n : ℕ, |w n φ| ≤ M n

theorem UniformTests.bound (h : UniformTests T w) (hK : IsCompact K) :
    ∃ b : ℕ, ∃ M : ℕ → Hilbert μ, Squares M ∧ ∀ φ ∈ T, Supported K φ →
      ∀ A : ℝ, 0 < A → SmallTest b A φ → ∀ n : ℕ, |w n φ| ≤ A • M n := by
  obtain ⟨b,M,hM,hb⟩ := h K hK
  refine ⟨b,M,hM,fun ψ ht hs A hA ha n => ?_⟩
  have hh := hb _ (T.smul_mem A⁻¹ ht) (hs.smul _) (ha.scale hA) n
  rw [map_smul,abs_smul_eq,abs_of_pos (inv_pos.mpr hA)] at hh
  have hi := smul_le_smul_of_nonneg_left hh hA.le
  rwa [smul_inv_smul₀ hA.ne'] at hi

end QINilpotent.PaperI.Areas
