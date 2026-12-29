module

public import QINilpotent.PaperI.ExteriorWindow.Triple

/-! Choose a single exterior length for every row. Positive return rules out any length smaller than three. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer Geometry
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} {c : ℕ} (C : CentralFiltration e c)
open Loops

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem choose_length {t : ℝ} (ht : t ≤ 1) :
    ∃ b : ℝ, 1 < b ∧ b ≤ 3 ∧ b*t ≤ 4/3 ∧ (b < 3 → 1 < b*t) := by
  by_cases h : 3*t ≤ 4/3
  · exact ⟨3,by norm_num,le_rfl,h,fun hl => (lt_irrefl _ hl).elim⟩
  have pos : 0 < t := by linarith
  refine ⟨(4/3)/t,(lt_div_iff₀ pos).mpr (by linarith),
    (div_le_iff₀ pos).mpr (by linarith),?_,?_⟩
  · rw [div_mul_cancel₀ _ pos.ne']
  intro _
  rw [div_mul_cancel₀ _ pos.ne']
  norm_num

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] in
theorem endpoint {ι : Type*} (f : ι → L →ₗ[ℝ] Hilbert μ)
    (sig : ∀ i, Signal e S (f i)) (X : L)
    (run : ∀ b : ℝ, 1 < b → b ≤ 3 →
      (∀ j, RayPower e (fun x p => size p (Scalar.integral e S (f j) x)) X (17/12/b)) →
      ∀ i, Signal.Result e S (f i) X b) :
    ∀ i, Signal.Result e S (f i) X 3 := by
  let P := fun t => ∀ j, RayPower e (fun x p => size p (Scalar.integral e S (f j) x)) X t
  have raw : P 1 := fun j => (sig j).raw X
  have ht : Height P := ⟨⟨1,zero_le_one,raw⟩,fun h u j => (u j).raise h⟩
  obtain ⟨b,hb,le,scale,strict⟩ := choose_length (Height.le zero_le_one raw)
  have pos := zero_lt_one.trans hb
  have result := run b hb le (ht.above ((lt_div_iff₀ pos).mpr (by linarith)))
  have eq : b = 3 := by
    refine le.eq_or_lt.resolve_right fun lt => ?_
    have pay : P (1/b) := fun j => (result j).power
    have low := (le_div_iff₀ pos).mp (Height.le (by positivity) pay)
    linarith [strict lt]
  rwa [eq] at result

end Exterior

end QINilpotent.PaperI
