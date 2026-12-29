module

public import QINilpotent.PaperI.AuditUniform.Majorant

/-! The supremum over tests may be taken inside every moment norm and inside the square function. -/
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
variable [MeasurableSpace L] {ν : Measure L} {m b : ℕ} {K : Set L}
    {φ : Kernel e} {q : Bool} {D : ℝ≥0∞ → ℝ}

def Class (μ : Measure Ω) (q : Bool) : (ℕ → Ω → ℝ) → Prop :=
  if q then Square μ else BoundedSeq μ

variable [IsProbabilityMeasure μ]

theorem Control.toClass {X : ℕ → Ω → ℝ} (a : Control μ q D X) (d : Allowance D) :
    Class μ q X := by
  cases q with
  | false => exact a.bounded d
  | true => exact a.square d

theorem Class.control {X : ℕ → Ω → ℝ} (a : Class μ q X) :
    ∃ D, Allowance D ∧ Control μ q D X := by
  cases q with
  | false =>
    change BoundedSeq μ X at a
    obtain ⟨D,d,t⟩ := a.bound
    refine ⟨D,d,⟨a.all,fun s w p hp ht => ?_⟩⟩
    rcases w with r | ⟨n,rfl⟩
    · contradiction
    unfold squareNorm
    simp only [Finset.sum_singleton,Real.sqrt_sq_eq_abs]
    exact (lpNorm_norm (a.all n).meas p).le.trans (t n p hp ht)
  | true =>
    change Square μ X at a
    obtain ⟨U,h,r⟩ := a.majorant
    refine ⟨_,⟨fun _ => lpNorm_nonneg,h.cost⟩,⟨a.all,fun s _ p _ ht => ?_⟩⟩
    apply lp_le_ae (squareNorm_moments a.all s).meas (h.all p ht)
    filter_upwards [r s] with o ho
    rw [squareNorm,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt ho).trans_eq (Real.sqrt_sq_eq_abs _)

theorem OnPool.of_majorant {B : ℕ → Ω → ℝ} (h : Control μ q D B)
    (meas : ∀ φ n, AEStronglyMeasurable (u φ n) μ)
    (t : ∀ φ : Kernel e, Supported K φ → Cancels ν m φ → SmallTest b 1 φ →
      ∀ n : ℕ, ∀ᵐ o ∂μ, |u φ n o| ≤ B n o) :
    OnPool μ q ν K m b u D := by
  intro φ s c a
  refine h.dominate (meas φ) (fun n => ?_)
  exact (t φ s c a n).mono fun _ e => e.trans (le_abs_self _)

variable [FiniteDimensional ℝ L] [BorelSpace L] [Measure.IsAddHaarMeasure ν]

theorem OnPool.majorant (a : OnPool μ q ν K m b u D) (p : Pairing μ u) (d : Allowance D)
    (k : IsCompact K) : ∃ B, Class μ q B ∧
    ∀ φ : Kernel e, Supported K φ → Cancels ν m φ →
      SmallTest (b + extra (finrank ℝ L)) 1 φ → ∀ n : ℕ, ∀ᵐ o ∂μ, |u φ n o| ≤ B n o := by
  obtain ⟨E⟩ := expansion e ν k m b
  have r := d.scale E.positive.le
  exact ⟨_,(Control.geometric r (E.finite a p d) E.nonneg).1.toClass (r.scale zero_le_two),
    fun _ s c t => E.bound a p d s c t⟩

theorem Outside.inside (a : Outside μ q ν m u) (p : Pairing μ u)
    (k : IsCompact K) : ∃ b : ℕ, ∃ B, Class μ q B ∧
    ∀ φ : Kernel e, Supported K φ → Cancels ν m φ →
      SmallTest b 1 φ → ∀ n : ℕ, ∀ᵐ o ∂μ, |u φ n o| ≤ B n o := by
  obtain ⟨b,_,h,t⟩ := a K k
  exact ⟨_,t.majorant p h k⟩

end QINilpotent.PaperI.Estimates.Uniform
