module

public import QINilpotent.PaperI.AuditUniform.Expansion
public import QINilpotent.PaperI.AuditUniform.Series

/-! A common linearity convention for weak pairings and pointwise distributions. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Uniform
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling

variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Kernel e → ℕ → Ω → ℝ}

/-- Separate null sets are allowed. -/
structure Pairing (μ : Measure Ω) (u : Kernel e → ℕ → Ω → ℝ) : Prop where
  scale : ∀ φ : Kernel e, ∀ c : ℝ, ∀ n : ℕ, ∀ᵐ o ∂μ, u (c • φ) n o = c * u φ n o
  residual : ∀ φ : Kernel e, ∀ r : ℕ, ∀ t : Fin r → Kernel e, ∀ z : Fin r → ℝ, ∀ n : ℕ,
    ∀ᵐ o ∂μ, u (φ - ∑ j, z j • t j) n o = u φ n o - ∑ j, z j * u (t j) n o

variable [MeasurableSpace L] {ν : Measure L} {m b : ℕ} {K : Set L}
    {φ : Kernel e} {q : Bool} {D : ℝ≥0∞ → ℝ}

def OnPool (μ : Measure Ω) (q : Bool) (ν : Measure L) (K : Set L) (m b : ℕ)
    (u : Kernel e → ℕ → Ω → ℝ) (D : ℝ≥0∞ → ℝ) : Prop :=
  ∀ φ : Kernel e, Supported K φ → Cancels ν m φ → SmallTest b 1 φ → Control μ q D (u φ)

/-- Uniform norm bound with the supremum taken outside the moment norm. -/
def Outside (μ : Measure Ω) (q : Bool) (ν : Measure L) (m : ℕ)
    (u : Kernel e → ℕ → Ω → ℝ) : Prop :=
  ∀ K : Set L, IsCompact K → ∃ b D, Allowance D ∧ OnPool μ q ν K m b u D

theorem OnPool.bound [IsProbabilityMeasure μ] (a : OnPool μ q ν K m b u D) (p : Pairing μ u)
    (s : Supported K φ) (c : Cancels ν m φ) {r : ℝ} (pos : 0 < r) (h : SmallTest b r φ) :
    Control μ q (fun t => r * D t) (u φ) := by
  have t := (a _ (s.smul r⁻¹) (c.smul r⁻¹) (h.scale pos)).scale pos.le
  have eq (n) : (u φ n) =ᵐ[μ] (fun o => r * u (r⁻¹ • φ) n o) := by
    filter_upwards [p.scale φ r⁻¹ n] with o r'
    rw [r',mul_inv_cancel_left₀ pos.ne']
  refine t.dominate (fun n => (t.all n).meas.congr (eq n).symm) (fun n => ?_)
  exact (eq n).mono fun _ e => (congrArg abs e).le

end QINilpotent.PaperI.Estimates.Uniform
