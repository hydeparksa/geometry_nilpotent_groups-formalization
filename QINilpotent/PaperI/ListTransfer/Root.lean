module

public import QINilpotent.PaperI.ListTransfer.Cover

/-! Passing between a square bound and a bound on the positive sum. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} {z : ℕ → ℤ} {u : ℕ → Hilbert μ} {v : ℤ → Hilbert μ}
    {U : Ω → ℝ} {a : Finset ℕ}

noncomputable def asVector {B : Ω → ℝ} (m : HasMoments μ B) : Hilbert μ :=
  (m 2 (by simp)).toLp B

theorem asVector_ae {B : Ω → ℝ} (m : HasMoments μ B) : (asVector m : Ω → ℝ) =ᵐ[μ] B :=
  MemLp.coeFn_toLp _

theorem asVector_all {B : Ω → ℝ} (m : HasMoments μ B) :
    HasMoments μ (asVector m : Ω → ℝ) := m.congr (asVector_ae _).symm

theorem asVector_pos {B : Ω → ℝ} (m : HasMoments μ B) (h : ∀ ω, 0 ≤ B ω) :
    0 ≤ asVector m := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [asVector_ae m] with ω e
  exact (h _).trans_eq e.symm

theorem asVector_poly {B : Ω → ℝ} (h : PolyMoments μ B) :
    PolyMoments μ (asVector h.all : Ω → ℝ) :=
  h.of_le (Lp.memLp _).aestronglyMeasurable ((asVector_ae h.all).mono fun _ e =>
    (congrArg _ e).le)

variable [IsProbabilityMeasure μ]

theorem root_le (x : ℝ) : Real.sqrt x ≤ 1 + |x| := by
  rcases le_total x 0 with h|h
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    positivity
  rw [abs_of_nonneg h]
  nlinarith [Real.sq_sqrt h,sq_nonneg (Real.sqrt x - 1)]

theorem square_of_sum (pos : ∀ n, 0 ≤ u n) (hU : PolyMoments μ U)
    (b : ∀ s : Finset ℕ, ∀ᵐ ω ∂μ, ∑ n ∈ s, u n ω ≤ U ω) :
    Square μ (fun n ω => Real.sqrt (u n ω)) := by
  let V := fun ω => 1 + |U ω|
  have hV : PolyMoments μ V := (PolyMoments.const (μ := μ) (1 : ℝ)).add hU.abs
  have zero := ae_all_iff.mpr (fun n => (Lp.coeFn_nonneg _).mpr (pos n))
  have a (s : Finset ℕ) : ∀ᵐ ω ∂μ, ∑ n ∈ s, Real.sqrt (u n ω) ^ 2 ≤ V ω ^ 2 := by
    filter_upwards [b s,zero] with ω h z
    simp only [Real.sq_sqrt (z _)]
    apply h.trans
    have le := le_abs_self (U ω)
    unfold V
    nlinarith [sq_nonneg |U ω|,abs_nonneg (U ω)]
  refine ⟨fun n p ht => (hV.all p ht).mono
    (Real.continuous_sqrt.comp_aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable) ?_,
    V,hV,a⟩
  simpa only [Finset.sum_singleton,sq_le_sq,Real.norm_eq_abs] using a {n}

omit [IsProbabilityMeasure μ] in
theorem square_vector_sum {B : ℕ → Ω → ℝ} (m : Square μ B) :
    ∃ U, PolyMoments μ U ∧ ∀ s : Finset ℕ,
      ∀ᵐ ω ∂μ, ∑ n ∈ s, asVector (m.all n).sq ω ≤ U ω := by
  obtain ⟨U,hU,b⟩ := m.majorant
  refine ⟨_,hU.sq,fun s => ?_⟩
  filter_upwards [b s,ae_all_iff.mpr (fun n => asVector_ae (m.all n).sq)] with ω ho e
  simpa only [e] using ho

end QINilpotent.PaperI.Transfer
