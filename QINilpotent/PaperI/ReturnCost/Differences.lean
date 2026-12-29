module

public import QINilpotent.PaperI.ReturnCost.Box

/-! The differences of both windows are controlled by a single test order, independent of the chosen letter. -/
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
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} {H : Stratified e δ i c}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    {K : ℝ≥0∞ → ℝ} {a₀ b k : ℝ} {d : Mode}
variable [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (hf : Continuous f) (old : BoxCost k (sample σ f))
    (test : Tested (d.space μ) (ν.map e.exp.symm) m
      (atHeight s (sampled e ν σ f hf)))

def order (c m : ℕ) := m + (c * m + 1 + 1)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] [BorelSpace L] in
include test in
theorem tested_paid (h : Cancels (ν.map e.exp.symm) m φ) :
    Paid d s (fun n => sampled e ν σ f hf n φ) := by
  obtain ⟨b,B,hB,hb⟩ := test.bound (value_compact φ).isCompact
  obtain ⟨A,hA,hφ⟩ := exists_smallTest φ b
  exact Mode.dominated (Mode.scale hB A) (fun _ => (Lp.memLp _).aestronglyMeasurable)
    fun n => (hb φ Subset.rfl h A (by linarith) hφ n).mono fun _ hz => hz.trans (le_abs_self _)

omit [IsTopologicalGroup G] [IsProbabilityMeasure μ] [BorelSpace G] [IsHaarMeasure ν] in
include hν in
theorem adjacent_high (σ : DyadicLaw G)
    (h : Profile (ν.map e.exp.symm) (order c m) φ) :
    Cancels (ν.map e.exp.symm) (order c m) (adjacent σ φ) :=
  h.difference (h.resize σ 1)

include hν in
omit [IsProbabilityMeasure μ] [BorelSpace G] [IsHaarMeasure ν] in
theorem adjacent_derivative (σ : DyadicLaw G) (H : Stratified e δ i c) (v : L)
    (h : Profile (ν.map e.exp.symm) (order c m) φ) :
    Cancels (ν.map e.exp.symm) m (diff (stratifiedLaw H) v (adjacent σ φ)) := by
  apply cancel_diff H
  apply (adjacent_high hν σ h).mono
  unfold order
  have b := Nat.mul_le_mul_left c (Nat.sub_le m 1)
  omega

include test hν in
omit [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
theorem potential_difference (h : Profile (ν.map e.exp.symm) (order c m) φ) :
    Paid d s (fun n => potential ν σ hf φ (n+1) - potential ν σ hf φ n) := by
  simp_rw [potential_sub hν hf σ]
  exact tested_paid hf test ((adjacent_high hν σ h).mono (by unfold order; omega))

include test old hν in
omit [IsTopologicalGroup G] in
theorem potential_paid (hs : 0 < s) (h : Profile (ν.map e.exp.symm) (order c m) φ) :
    Paid d s (potential ν σ hf φ) := by
  refine Paid.prefix hs ?_ (potential_difference hν hf test h)
  simpa only [potential,neg_one_smul] using ((sampled_cost ν hf old φ).scale (-1)).poly 0

include test hν in
omit [IsProbabilityMeasure μ] in
theorem residual_difference (H : Stratified e δ i c) (l : Letters σ e w a) (j : ι)
    (h : Profile (ν.map e.exp.symm) (order c m) φ) :
    Paid d (s-a j) (fun n => residual ν σ hf (stratifiedLaw H) (w j) (a j) φ (n+1) -
      residual ν σ hf (stratifiedLaw H) (w j) (a j) φ n) := by
  have hψ := tested_paid hf test (adjacent_derivative hν σ H (w j) h)
  let v := fun n => sampled e ν σ f hf n (diff (stratifiedLaw H) (w j) (adjacent σ φ))
  have eq (n : ℕ) :
      lower (s-a j) (fun n => -((2^n : ℝ)^a j)⁻¹ • v n) n =
      lower s (fun n => (-1:ℝ) • v n) n := by
    have ne : (2^n : ℝ)^a j ≠ 0 := by positivity
    rw [lower,lower,smul_smul,smul_smul,Real.rpow_sub (by positivity)]
    congr 1
    field_simp
  simp_rw [residual_sub hν hf (stratifiedLaw H) l]
  change d.space μ (fun n => ⇑(lower (s-a j) (fun n => -((2^n : ℝ)^a j)⁻¹ • v n) n))
  simp_rw [eq]
  exact hψ.scale (-1)

end QINilpotent.PaperI.Returns
