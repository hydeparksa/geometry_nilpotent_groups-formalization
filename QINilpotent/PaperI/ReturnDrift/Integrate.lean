module

public import QINilpotent.PaperI.ReturnDrift.Fixed

/-! Integrate the slope on the chosen flow. Its constant term gives exactly the linear drift. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    {K : ℝ≥0∞ → ℝ} {a₀ b k : ℝ} {d : Mode}
variable (hf : Continuous f) (err : DefectCost σ S f s) (P : Spatial S)
variable [IsInvInvariant ν] (law : smoothLaw e)
    (l : Letters σ e w a) {v : L}
    (old : ∀ b : ℝ, a₀ < b → BoxCost b (sample σ f))

include l hf in
omit [IsProbabilityMeasure μ] in
theorem integrate_speed (φ : Kernel e) (j : ι) (x : Hilbert μ) (n : ℕ) (t : ℝ) :
    (∫ u in (0:ℝ)..t, speedAt ν law σ f (w j) (a j) φ n (e.exp (u • w j)) - x) =
      smoothAt ν σ f n (e.exp (t • w j)) φ - t • x - sampled e ν σ f hf n φ := by
  let D (u : ℝ) := speedAt ν law σ f (w j) (a j) φ n (e.exp (u • w j))
  have C : Continuous D := continuous_iff_continuousAt.mpr fun t =>
    (speed_line hf ν law l (w j) (a j) j φ n t).continuousAt
  have B (u : ℝ) : HasDerivAt
      (fun r : ℝ => smoothAt ν σ f n (e.exp (r • w j)) φ - r • x) (D u - x) u := by
    have e : HasDerivAt (fun r : ℝ => r • x) x u := by
      simpa only [one_smul] using (hasDerivAt_id' u).smul_const x
    exact (smooth_line hf ν law l j φ n u).fun_sub e
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => B s) ((C.sub continuous_const).intervalIntegrable _ _)
  simpa only [zero_smul,e.zero,sub_zero,smoothAt_one ν σ hf] using! d

include l err P in
theorem integrated_slope [IsMulRightInvariant ν]
    (j : ι) (hfix : ∀ g, S.T g x = x)
    (h : Paid .single (s-a j) (fun n => residual ν σ hf law (w j) (a j) φ n - x)) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ n : ℕ, ∀ t : ℝ, |t| ≤ (2^n : ℝ)^a j →
      Bound (fun p => K p * (2^n : ℝ)^s)
        (smoothAt ν σ f n (e.exp (t • w j)) φ - t • x - sampled e ν σ f hf n φ) := by
  have c := speed_shift hf err P ν law h
  simp_rw [hfix] at c
  obtain ⟨K,hK,b⟩ := line_box (F := fun n g => speedAt ν law σ f (w j) (a j) φ n g - x)
    l j 1 c
  simp only [one_mul] at b
  refine ⟨K,hK,fun n t ht => ?_⟩
  rw [← integrate_speed hf law l φ j x n t]
  have C : Continuous (fun u : ℝ => speedAt ν law σ f (w j) (a j) φ n (e.exp (u • w j))) :=
    continuous_iff_continuousAt.mpr fun t =>
      (speed_line hf ν law l (w j) (a j) j φ n t).continuousAt
  refine (segment_signed ((C.sub continuous_const).intervalIntegrable _ _)
    (fun u hu => b n u (hu.trans ht))).mono fun p => ?_
  exact (mul_le_mul_of_nonneg_right ht (mul_nonneg (hK.nonneg p) (by positivity))).trans_eq
    (by rw [mul_left_comm,← Real.rpow_add (by positivity),add_sub_cancel])

end QINilpotent.PaperI.Returns
