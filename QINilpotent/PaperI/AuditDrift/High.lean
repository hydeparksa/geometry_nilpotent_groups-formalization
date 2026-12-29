module

public import QINilpotent.PaperI.ReturnDrift.Box
public import QINilpotent.PaperI.AuditUniform.Theorem

/-! The bounded tests for a measurable increment pass to a continuous approximation. We use moment bounds on each test separately to avoid assuming bounds on the pointwise supremum. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

variable {D : ℝ≥0∞ → ℝ} {Y : ℕ → Hilbert μ}

theorem bounded_tests :
    Uniform.Control μ false D (fun n o => Y n o) ↔ ∀ n, Bound D (Y n) := by
  constructor
  · intro h n
    exact ⟨h.all n,h.row n⟩
  intro h
  refine ⟨fun n => (h n).all,fun s w p hp ht => ?_⟩
  rcases w with r | ⟨n,rfl⟩
  · contradiction
  unfold squareNorm
  simp only [Finset.sum_singleton,Real.sqrt_sq_eq_abs]
  exact (lpNorm_norm ((h n).all p ht).aestronglyMeasurable p).le.trans ((h n).le p hp ht)

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [IsProbabilityMeasure μ]
    {F : G → Hilbert μ} {K : Set L} {b : ℕ} {φ : Kernel e}

/-- The pairing is the ordinary integral against a compact test. -/
noncomputable def reading (ν : Measure G) (σ : DyadicLaw G)
    (s : ℝ) (f : G → Hilbert μ) (φ : Kernel e) (n : ℕ) :=
  ((2^n : ℝ)^s)⁻¹ • ∫ y, φ.val y • sample σ f n y ∂ν

theorem error_estimate (k : IsCompact K) (sp : Supported K φ)
    (a : SmallTest b 1 φ) (n : ℕ) (d : Allowance D)
    (h : ∀ g ∈ e.exp '' K, Bound (fun p => D p * (2^n : ℝ)^s) (sample σ f n g))
    (hf : Integrable (fun y => φ.val y • sample σ f n y) ν) :
    Bound (fun p => ν.real (e.exp '' K) * D p) (reading ν σ s f φ n) := by
  have hk := k.image e.exp.continuous
  have hp (p) : 0 ≤ D p * (2^n : ℝ)^s := mul_nonneg (d.nonneg p) (by positivity)
  have z (g) (hg : g ∈ e.exp '' K) : Bound (fun p => D p * (2^n : ℝ)^s)
      (φ.val g • sample σ f n g) :=
    ((h g hg).smul _).mono fun p => mul_le_of_le_one_left (hp p) (Areas.test_bound a g)
  have r := Bound.setIntegral hk.measurableSet hk.measure_lt_top.ne hf.integrableOn hp z
  rw [reading,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.exp '' K)
    (fun g hg => by rw [Areas.supported_zero sp hg,zero_smul])]
  refine (r.scale (by positivity : 0 ≤ ((2^n : ℝ)^s)⁻¹)).mono fun _ => ?_
  rw [mul_left_comm,mul_comm _ ((2^n:ℝ)^s),inv_mul_cancel_left₀ (by positivity)]

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {m : ℕ}

include hν in
omit [IsTopologicalGroup G] in
theorem high_approx (d : BoxCost s (sample σ (F-f))) (hF : Continuous F)
    (int : ∀ φ : Kernel e, Cancels (ν.map e.exp.symm) m φ →
      ∀ n, Integrable (fun y => φ.val y • sample σ f n y) ν)
    (high : Uniform.Outside μ false (ν.map e.exp.symm) m
      (fun (φ : Kernel e) n o => reading ν σ s f φ n o)) :
    High (BoundedSeq μ) (ν.map e.exp.symm) (atHeight s (sampled e ν σ F hF)) := by
  let _ := hν
  apply (Uniform.high_iff (q := false) _).mp
  refine ⟨m,fun K k => ?_⟩
  obtain ⟨b,B,hB,h⟩ := high K k
  obtain ⟨D,hD,w⟩ := d _ (k.image e.exp.continuous)
  refine ⟨b,_,hB.add (hD.scale (measureReal_nonneg (μ := ν) (s := e.exp '' K))),
    fun φ sp c a => ?_⟩
  apply bounded_tests.mpr
  intro n
  have hi := int φ c n
  have hI := pair_int ν _ (sample_cont σ hF n) φ
  have hi' : Integrable (fun y => φ.val y • sample σ (F-f) n y) ν := by
    simpa only [sample,Pi.sub_apply,smul_sub] using! hI.sub hi
  have he : reading ν σ s f φ n + reading ν σ s (F-f) φ n =
      atHeight s (sampled e ν σ F hF) n φ := by
    rw [reading,reading,← smul_add,← integral_add hi hi']
    simp only [sample,Pi.sub_apply,smul_sub,add_sub_cancel]
    rfl
  rw [← he]
  exact ((bounded_tests.mp (h φ sp c a)) n).add
    (error_estimate k sp a n hD (w n) hi')

end QINilpotent.PaperI.Returns
