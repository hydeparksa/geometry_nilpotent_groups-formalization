module

public import QINilpotent.PaperI.ThresholdMarking.Limit
public import QINilpotent.PaperI.ThresholdFlag.Bounds

/-! The logarithmic sum controls the full operator norm of the second marking, including at the divergent threshold. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
variable {V Z : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {α : L →ₗ[ℝ] Values V E} (B : L →ₗ[ℝ] Z) (γ : V →ₗ[ℝ] V →ₗ[ℝ] Z)
    {w : ℝ → ℝ} (hw : Envelope w) {z : ℕ → Values V E}
variable (growth : Rows e S α w)
    {ι : Type*} [Fintype ι] (F : Flag e S ι) (h : ∀ j, Plain e (F.cuts hS j) α (z j))

include hw growth h

omit [FiniteDimensional ℝ V] in
theorem stop_row (Y : L) (f g : Dual ℝ V) : Rate w (fun j => ⟪z j f,α Y g⟫) := by
  obtain ⟨a,ha⟩ := growth Y f
  obtain ⟨b,hb⟩ := growth Y g
  choose c hc using fun i => growth (F.X i) f
  let k := Frequency.factor * ∑ i, c i
  have hk : 0 ≤ k := mul_nonneg Frequency.factor_pos.le
    (Finset.sum_nonneg fun i _ => (hc i).nonneg hw)
  have he (j) : ‖z j f‖ ≤ k * w (radius j) :=
    F.bound hS j (α := fun Y => α Y f) hc (h j f).1 (h j f).2
  have h₁ := ha.nonneg hw
  have h₂ := hb.nonneg hw
  have h₃ := hw.pos le_rfl
  exact ⟨a*w 1*‖α Y g‖ + 5*a*b + (2*a+2*k)*b,by positivity,fun j =>
    finite_bound hS hw ha hb ((h j f).2 Y) j hk (he j)⟩

theorem stop_point (Y : L) : Rate w (fun j => marking B γ (z j) α Y) := by
  simp_rw [marking_apply,pair_formula]
  exact (Rate.const hw _).add ((Rate.sum fun i => Rate.sum fun k =>
    (stop_row hS hw growth F h Y ((finBasis ℝ V).coord i) ((finBasis ℝ V).coord k)).vector
      (γ (finBasis ℝ V i) (finBasis ℝ V k))).scale (1/2))

theorem markrate [FiniteDimensional ℝ L] :
    Rate w (fun j => (marking B γ (z j) α).toContinuousLinearMap) :=
  Rate.linear (stop_point hS B γ hw growth F h)

end Threshold

end QINilpotent.PaperI
