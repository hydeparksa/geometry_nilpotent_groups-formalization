module

public import QINilpotent.PaperI.EstimateTests.Size

/-! Bounds for the averaged primitives used in Paper II §2. Integrating a
family of translates against a compact probability measure costs no
derivatives of the translated test. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

universe u v
variable {L : Type u} {Y : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {S : Set Y} {n : ℕ} {A : ℝ}

/-- One step of differentiation with a compact parameter domain. -/
theorem partial_parameter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : L → Y → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hS : IsCompact S) :
    let g (z : L) (y : Y) := fderiv ℝ (fun t => f t y) z
    ContDiff ℝ ∞ (Function.uncurry g) ∧
    fderiv ℝ (fun z => ∫ y in S, f z y ∂μ) = fun z => ∫ y in S, g z y ∂μ := by
  intro g
  refine ⟨(hf.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv contDiff_fst (by simp),?_⟩
  funext z
  exact (hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := μ) (f := f) (x₀ := z)
    univ_mem hS hS.measure_lt_top.ne Subset.rfl (hf.of_le (by simp)).contDiffOn).fderiv

theorem jet_integral_aux {E : Type (max u v)} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : L → Y → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hS : IsCompact S)
    (x : L) (h : ∀ y ∈ S, ‖iteratedFDeriv ℝ n (fun z => f z y) x‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (fun z => ∫ y in S, f z y ∂μ) x‖ ≤ A * μ.real S := by
  induction n generalizing E with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at h ⊢
    exact norm_setIntegral_le_of_norm_le_const hS.measure_lt_top h
  | succ n ih =>
    obtain ⟨hg,eq⟩ := partial_parameter (μ := μ) hf hS
    rw [← norm_iteratedFDeriv_fderiv,eq]
    apply ih hg
    intro y hy
    change ‖iteratedFDeriv ℝ n (fderiv ℝ (fun t => f t y)) x‖ ≤ A
    rw [norm_iteratedFDeriv_fderiv]
    exact h y hy

/-- Bound a derivative after integrating over a compact parameter set. -/
theorem jet_integral {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : L → Y → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hS : IsCompact S)
    (x : L) (h : ∀ y ∈ S, ‖iteratedFDeriv ℝ n (fun z => f z y) x‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (fun z => ∫ y in S, f z y ∂μ) x‖ ≤ A * μ.real S := by
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at h ⊢
    exact norm_setIntegral_le_of_norm_le_const hS.measure_lt_top h
  | succ n =>
    obtain ⟨hg,eq⟩ := partial_parameter (μ := μ) hf hS
    rw [← norm_iteratedFDeriv_fderiv,eq]
    apply jet_integral_aux (E := L →L[ℝ] E) hg hS
    intro y hy
    change ‖iteratedFDeriv ℝ n (fderiv ℝ (fun t => f t y)) x‖ ≤ A
    rw [norm_iteratedFDeriv_fderiv]
    exact h y hy

variable {p k : L → ℝ} {a : L} {B C : ℝ}

theorem straight_size (hp : ContDiff ℝ ∞ p) (h : ∀ x, ‖iteratedFDeriv ℝ n p x‖ ≤ A)
    (x v : L) : ‖iteratedFDeriv ℝ n (fun z => straightAverage p z v) x‖ ≤ A := by
  have sm : ContDiff ℝ ∞ (Function.uncurry (fun z : L => fun t : ℝ => p (z + t • v))) :=
    hp.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  have eq : A * volume.real (Icc (0 : ℝ) 1) = A := by simp [Real.volume_real_Icc]
  refine (jet_integral (μ := volume) sm isCompact_Icc x ?_).trans eq.le
  intro t _
  rw [iteratedFDeriv_comp_add_right]
  exact h _

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsFiniteMeasureOnCompacts ν] {K : Set L}

theorem flux_size (hp : ContDiff ℝ ∞ p) (hk : ContDiff ℝ ∞ k)
    (hK : IsCompact K) (sub : tsupport k ⊆ K) (l : L →ₗ[ℝ] ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h₁ : ∀ x, ‖iteratedFDeriv ℝ n p x‖ ≤ A) (h₂ : ∀ y, ‖k y‖ ≤ B)
    (h₃ : ∀ y ∈ K, ‖l (a-y)‖ ≤ C) (x : L) :
    ‖iteratedFDeriv ℝ n (flux ν a p k l) x‖ ≤ B * C * A * ν.real K := by
  let f (z y : L) := k y * l (a-y) * straightAverage p z (a-y)
  have sm : ContDiff ℝ ∞ (Function.uncurry f) := flux_smooth_pair hp hk _ _
  have ck := hK.of_isClosed_subset (isClosed_tsupport k) sub
  refine (jet_integral sm ck x ?_).trans (mul_le_mul_of_nonneg_left
    (measureReal_mono sub hK.measure_lt_top.ne) (by positivity))
  intro y hy
  have d : ContDiff ℝ ∞ (fun z => straightAverage p z (a-y)) :=
    (straight_smooth hp).comp (contDiff_id.prodMk contDiff_const)
  change ‖iteratedFDeriv ℝ n ((k y * l (a-y)) • fun z => straightAverage p z (a-y)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (d.of_le (by simp)).contDiffAt,norm_smul,norm_mul]
  exact mul_le_mul (mul_le_mul (h₂ y) (h₃ y (sub hy)) (norm_nonneg _) hb)
    (straight_size hp h₁ _ _) (norm_nonneg _) (by positivity)

end QINilpotent.PaperI.Estimates
