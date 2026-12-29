module

public import QINilpotent.PaperI.ListSquare.Series

/-! A single bound for an increasing family, by summing successive differences. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℕ → Ω → ℝ} {K : ℝ≥0∞ → ℝ}

theorem envelope (hk : Allowance K) (m : ∀ n, HasMoments μ (B n)) (z : ∀ ω, B 0 ω = 0)
    (inc : ∀ ω, Monotone fun n => B n ω)
    (b : ∀ n, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → lpNorm (B n) p μ ≤ K p) :
    ∃ U, PolyMoments μ U ∧ ∀ᵐ ω ∂μ, ∀ n, B n ω ≤ U ω := by
  let d := fun n ω => B (n+1) ω - B n ω
  have pos (n : ℕ) (ω : Ω) : 0 ≤ d n ω := sub_nonneg.mpr (inc ω n.le_succ)
  have md (n : ℕ) : HasMoments μ (d n) := fun p ht => (m _ p ht).sub (m _ p ht)
  have eq (n : ℕ) (ω : Ω) : ∑ j ∈ Finset.range n, d j ω = B n ω := by
    simpa only [d,z,sub_zero] using Finset.sum_range_sub (fun j => B j ω) n
  have bd (s : Finset ℕ) (p : ℝ≥0∞) (hp : 2 ≤ p) (ht : p ≠ ∞) :
      lpNorm (fun ω => ∑ j ∈ s, d j ω) p μ ≤ K p := by
    obtain ⟨n,hs⟩ := s.exists_nat_subset_range
    apply le_trans _ (b n p hp ht)
    apply lp_le_ae (HasMoments.sum s (fun j _ => md j)).meas (m n p ht)
    refine Eventually.of_forall fun ω => ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => pos j ω)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => pos j ω)).trans
      ((eq n ω).le.trans (le_abs_self _))
  refine ⟨_,moments_tsum_of_positive hk md pos bd,?_⟩
  filter_upwards [summable_ae_of_positive md pos (fun s => bd s 2 le_rfl (by simp))]
    with ω h n
  exact (eq n ω).ge.trans (h.sum_le_tsum _ (fun j _ => pos j ω))

noncomputable def squareNorm (s : Finset ℕ) (B : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (∑ j ∈ s, B j ω ^ 2)

theorem squareNorm_moments (m : ∀ n, HasMoments μ (B n)) (s : Finset ℕ) :
    HasMoments μ (squareNorm s B) := by
  have h := HasMoments.sum s fun j _ => (m j).sq
  intro p ht
  apply ((h p ht).add (memLp_const (1 : ℝ))).mono (Real.continuous_sqrt.comp_aestronglyMeasurable h.meas)
  refine Eventually.of_forall fun ω => ?_
  have eq := Real.sq_sqrt (Finset.sum_nonneg fun j (_ : j ∈ s) => sq_nonneg (B j ω))
  change ‖Real.sqrt (∑ j ∈ s, B j ω ^ 2)‖ ≤ ‖(∑ j ∈ s, B j ω ^ 2) + 1‖
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  nlinarith [sq_nonneg (Real.sqrt (∑ j ∈ s, B j ω ^ 2) - 1)]

theorem Square.of_norm (hk : Allowance K) (m : ∀ n, HasMoments μ (B n))
    (b : ∀ n, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → lpNorm (squareNorm (Finset.range n) B) p μ ≤ K p) :
    Square μ B := by
  obtain ⟨U,hU,a⟩ := envelope hk (fun n => squareNorm_moments m (Finset.range n))
    (fun ω => by simp [squareNorm])
    (fun ω _ _ ij => Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono ij) (fun _ _ _ => sq_nonneg _))) b
  refine ⟨m,U,hU,fun s => ?_⟩
  obtain ⟨n,hs⟩ := s.exists_nat_subset_range
  filter_upwards [a] with ω ho
  have t := pow_le_pow_left₀ (Real.sqrt_nonneg _) (ho n) 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at t
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans t

end QINilpotent.PaperI.Scaling
