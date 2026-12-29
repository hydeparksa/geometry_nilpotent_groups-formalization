module

public import QINilpotent.PaperI.ListTransfer.Maximum

/-! Restriction of a two-sided estimate to a subsequence of scales. -/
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

noncomputable def extend (z : ℕ → ℤ) (u : ℕ → Hilbert μ) (i : ℤ) := u (Function.invFun z i)

theorem extend_val (hz : Function.Injective z) (u : ℕ → Hilbert μ) (n : ℕ) :
    extend z u (z n) = u n := congrArg u (Function.leftInverse_invFun hz n)

theorem extend_moments (z : ℕ → ℤ) (m : ∀ n, HasMoments μ (u n : Ω → ℝ)) (i : ℤ) :
    HasMoments μ (extend z u i : Ω → ℝ) := m _

theorem image_field (hz : Function.Injective z) (a : Finset ℕ) (v : ℤ → Hilbert μ) :
    Shape.square.field (a.image z) v = squareNorm a (fun n => (v (z n) : Ω → ℝ)) := by
  ext ω
  simp only [Shape.field,Shape.read,squareNorm,Finset.sum_image hz.injOn]

theorem image_sum (hz : Function.Injective z) (a : Finset ℕ) (v : ℤ → Hilbert μ) :
    ∑ i ∈ a.image z, v i = ∑ n ∈ a, v (z n) := Finset.sum_image hz.injOn

theorem image_prefix (hz : StrictMono z) {n N : ℕ} (hn : n < N) (u : ℕ → Hilbert μ) :
    ∑ i ∈ headSet ((Finset.range N).image z) (z n), extend z u i =
      ∑ j ∈ Finset.range (n+1), u j := by
  have eq : headSet ((Finset.range N).image z) (z n) = (Finset.range (n+1)).image z := by
    ext i
    simp only [headSet,Finset.mem_filter,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,le⟩
      exact ⟨j,Nat.lt_succ_iff.mpr (hz.le_iff_le.mp le),rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hn,rfl⟩,hz.monotone (Nat.lt_succ_iff.mp hj)⟩
  rw [eq,image_sum hz.injective]
  simp only [extend_val hz.injective]

theorem squareNorm_bound [IsProbabilityMeasure μ]
    (m : ∀ n, HasMoments μ (u n : Ω → ℝ))
    (hU : PolyMoments μ U)
    (b : ∀ᵐ ω ∂μ, ∑ n ∈ a, u n ω ^ 2 ≤ U ω ^ 2) (ht : p ≠ ∞) :
    lpNorm (squareNorm a (fun i => (u i : Ω → ℝ))) p μ ≤ lpNorm U p μ := by
  apply lp_le_ae (squareNorm_moments m a).meas (hU.all p ht)
  filter_upwards [b] with ω ho
  rw [squareNorm,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt ho).trans_eq (Real.sqrt_sq_eq_abs _)

theorem poly_norm (hU : PolyMoments μ U) : Allowance (fun p => lpNorm U p μ) :=
  ⟨fun _ => lpNorm_nonneg,hU.cost⟩

theorem subseries [IsProbabilityMeasure μ] {B : ℕ → Ω → ℝ}
    (m : ∀ n, HasMoments μ (B n)) (pos : ∀ n ω, 0 ≤ B n ω)
    (hU : PolyMoments μ U)
    (b : ∀ a : Finset ℕ, ∀ᵐ ω ∂μ, ∑ n ∈ a, B n ω ≤ U ω) :
    PolyMoments μ (fun ω => ∑' n, B n ω) := by
  refine moments_tsum_of_positive (poly_norm hU) m pos (fun a p _ ht => ?_)
  apply lp_le_ae (HasMoments.sum a (fun n _ => m n)).meas (hU.all p ht)
  filter_upwards [b a] with ω ho
  rw [abs_of_nonneg (Finset.sum_nonneg fun n _ => pos n ω)]
  exact ho.trans (le_abs_self _)

end QINilpotent.PaperI.Transfer
