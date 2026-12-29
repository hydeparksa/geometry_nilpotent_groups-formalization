module

public import QINilpotent.PaperI.ListInside.Mix

/-! A common majorant obtained by integrating the moduli of a bounded
family of square functions. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : ℕ → Hilbert μ} {s : Finset ℕ} {p : ℝ≥0∞}
    {T : Type*} [MeasurableSpace T] {κ : Measure T} [IsFiniteMeasure κ]
    {F : ℕ → T → Hilbert μ} {C : ℝ}

theorem squareNorm_abs (s : Finset ℕ) (u : ℕ → Hilbert μ) :
    squareNorm s (fun i => ((|u i| : Hilbert μ) : Ω → ℝ)) =ᵐ[μ]
      squareNorm s (fun i => (u i : Ω → ℝ)) := by
  filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_abs (u i))] with ω e
  simp only [squareNorm,e,sq_abs]

theorem squareNorm_term (s : Finset ℕ) (u : ℕ → Hilbert μ) {i : ℕ} (hi : i ∈ s) (ω : Ω) :
    |u i ω| ≤ squareNorm s (fun j => (u j : Ω → ℝ)) ω := by
  rw [squareNorm,← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),sq_abs,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (u j ω)) hi

variable [IsProbabilityMeasure μ] {K : ℝ≥0∞ → ℝ}

theorem integral_moduli (hk : Allowance K)
    (hi : ∀ i, Integrable (fun t => |F i t|) κ)
    (m : ∀ i t, HasMoments μ (F i t : Ω → ℝ))
    (b : ∀ t N, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      lpNorm (squareNorm (Finset.range N) (fun i => (F i t : Ω → ℝ))) p μ ≤ K p) :
    Square μ (fun i => ((∫ t, |F i t| ∂κ : Hilbert μ) : Ω → ℝ)) := by
  let A := fun i t => |F i t|
  have M (i : ℕ) (t : T) : HasMoments μ (A i t : Ω → ℝ) := moments_abs (m i t)
  have bd (t : T) (N : ℕ) (p : ℝ≥0∞) (hp : 2 ≤ p) (ht : p ≠ ∞) :
      lpNorm (squareNorm (Finset.range N) (fun i => (A i t : Ω → ℝ))) p μ ≤ K p := by
    exact (lp_ae _ (squareNorm_abs _ (fun i => F i t))).le.trans (b t N p hp ht)
  apply Square.of_norm (hk.scale (measureReal_nonneg (μ := κ) (s := univ)))
  · intro i
    apply integral_all MeasurableSet.univ (measure_ne_top κ _) (hi i)
      (fun t h => (h (mem_univ t)).elim) (fun t _ => M i t)
    intro p hp ht
    refine ⟨K p,hk.nonneg p,fun t _ => ?_⟩
    apply le_trans _ (bd t (i+1) p hp ht)
    apply lp_le_ae (M _ _).meas ((squareNorm_moments (fun i => M i t) _) p ht)
    exact ae_of_all _ fun ω => (squareNorm_term _ (fun j => A j t) (Finset.mem_range.mpr i.lt_succ_self) ω).trans
      (le_abs_self _)
  exact fun N p hp ht => mixed_bound hi M (hk.nonneg p) (fun t => bd t N p hp ht) hp ht

omit [IsFiniteMeasure κ] [IsProbabilityMeasure μ] in
theorem modulus_dominate {f : T → Hilbert μ} {w : T → ℝ}
    (i : Integrable (fun t => w t • f t) κ) (m : Integrable (fun t => |f t|) κ)
    (b : ∀ t, |w t| ≤ C) :
    |∫ t, w t • f t ∂κ| ≤ C • ∫ t, |f t| ∂κ := by
  rw [← integral_smul]
  apply abs_integral i (m.smul C)
  intro t
  rw [abs_smul_eq]
  exact smul_le_smul_of_nonneg_right (b t) (abs_nonneg _)

end QINilpotent.PaperI.Transfer
