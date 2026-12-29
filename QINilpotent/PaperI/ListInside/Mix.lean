module

public import QINilpotent.PaperI.ListInside.Unit

/-! The mixed-norm triangle inequality for finite families. Normalise
at the integral, so that scalar estimates alone suffice. -/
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

noncomputable def normal (s : Finset ℕ) (u : ℕ → Hilbert μ) (i : ℕ) :=
  multiply (μ := μ) (unit_meas s u i) (unit_bound s u i)

noncomputable def mix (s : Finset ℕ) (u v : ℕ → Hilbert μ) :=
  ∑ i ∈ s, normal s u i (v i)

theorem mix_ae (s : Finset ℕ) (u v : ℕ → Hilbert μ) :
    (mix s u v : Ω → ℝ) =ᵐ[μ] fun ω => ∑ i ∈ s, unitWeight s u i ω * v i ω := by
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i => normal s u i (v i)),ae_all_iff.mpr
    (fun i => multiply_ae (unit_meas s u i) (unit_bound s u i) (v i))] with ω ho e
  exact ho.trans (Finset.sum_congr rfl fun i _ => e i)

theorem mix_self (s : Finset ℕ) (u : ℕ → Hilbert μ) :
    (mix s u u : Ω → ℝ) =ᵐ[μ] squareNorm s (fun i => (u i : Ω → ℝ)) := by
  filter_upwards [mix_ae s u u] with ω h
  let A := squareNorm s (fun i => (u i : Ω → ℝ)) ω
  have eq : A ^ 2 = ∑ i ∈ s, u i ω ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [h]
  calc
    _ = ∑ i ∈ s, (u i ω)^2 / A := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [unitWeight,hi,ite_true,div_mul_eq_mul_div,sq,A]
    _ = A := by
      rw [← Finset.sum_div,← eq]
      by_cases h : A = 0
      · simp [h]
      rw [sq,mul_div_cancel_right₀ _ h]

theorem mix_le (s : Finset ℕ) (u v : ℕ → Hilbert μ) :
    ∀ᵐ ω ∂μ, |mix s u v ω| ≤ squareNorm s (fun i => (v i : Ω → ℝ)) ω := by
  filter_upwards [mix_ae s u v] with ω e
  rw [e,squareNorm,← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),sq_abs,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (unit_sum _ _ _))

omit [IsFiniteMeasure κ] in
theorem integral_mix (s : Finset ℕ) (u : ℕ → Hilbert μ) (hi : ∀ i, Integrable (F i) κ) :
    ∫ t, mix s u (fun i => F i t) ∂κ = mix s u (fun i => ∫ t, F i t ∂κ) := by
  unfold mix
  rw [integral_finsetSum s (fun i _ => (normal s u i).integrable_comp (hi i))]
  exact Finset.sum_congr rfl fun i _ => (normal s u i).integral_comp_comm (hi i)

theorem mixed_bound [IsProbabilityMeasure μ] (hi : ∀ i, Integrable (F i) κ)
    (m : ∀ i t, HasMoments μ (F i t : Ω → ℝ)) (hC : 0 ≤ C)
    (b : ∀ t, lpNorm (squareNorm s (fun i => (F i t : Ω → ℝ))) p μ ≤ C)
    (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (squareNorm s (fun i => ((∫ t, F i t ∂κ : Hilbert μ) : Ω → ℝ))) p μ ≤
      κ.real univ * C := by
  let u := fun i => ∫ t, F i t ∂κ
  let v := fun t => mix s u (fun i => F i t)
  have int : Integrable v κ := integrable_finsetSum _
    fun i _ => (normal s u i).integrable_comp (hi i)
  have M (t : T) := (squareNorm_moments (fun i => m i t) s) p ht
  have e (t : T) : ∀ᵐ ω ∂μ, |v t ω| ≤ |squareNorm s (fun i => (F i t : Ω → ℝ)) ω| :=
    (mix_le s u _).mono fun _ h => h.trans (le_abs_self _)
  have q := (integral_moment MeasurableSet.univ (measure_ne_top κ _) int
    (fun t h => (h (mem_univ t)).elim) (le_trans (by norm_num) hp) hC
    (fun t _ => (M t).mono (Lp.memLp _).aestronglyMeasurable (e t))
    (fun t _ => (lp_le_ae (Lp.memLp _).aestronglyMeasurable (M t) (e t)).trans (b t))).2
  rw [← lp_ae p (mix_self s u)]
  unfold v at q
  rw [integral_mix _ _ hi] at q
  exact q

end QINilpotent.PaperI.Transfer
