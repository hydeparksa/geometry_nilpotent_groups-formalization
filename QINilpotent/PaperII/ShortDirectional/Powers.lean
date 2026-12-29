module

public import QINilpotent.PaperII.Decay.Dimension
public import QINilpotent.PaperII.ShortDirectional.Polynomial

/-! The finite collection of unknowns is the span of the powers actually tested. Pointwise continuity of the reading functions is enough here. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Complex
variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (l : S → (E →L[ℝ] ℝ)) (n : ℕ)

noncomputable def power (s : S) (y : E) : ℂ := (l s y : ℂ) ^ n

noncomputable def readings : Submodule ℝ (E → ℂ) :=
  Submodule.span ℝ (range (power l n))

noncomputable def point (s : S) : readings l n :=
  ⟨power l n s,Submodule.subset_span (mem_range_self s)⟩

omit [FiniteDimensional ℝ E] in
theorem spans : Submodule.span ℝ (range (point l n)) = ⊤ := by
  apply Submodule.map_injective_of_injective (f := (readings l n).subtype)
    (Submodule.subtype_injective _)
  rw [Submodule.map_top,Submodule.range_subtype,Submodule.map_span,← range_comp]
  rfl

omit [FiniteDimensional ℝ E] in
theorem finite_degree : readings l n ≤ Decay.polys E (n+1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s,rfl⟩
  change Poly (n+1) (power l n s)
  unfold power
  induction n with
  | zero => simp only [pow_zero]; exact .const _ _
  | succ n ih =>
    simpa only [pow_succ',Complex.real_smul] using! Poly.mul (l s).toLinearMap ih

instance finite_readings : FiniteDimensional ℝ (readings l n) :=
  FiniteDimensional.of_injective (Submodule.inclusion (finite_degree l n))
    (Submodule.inclusion_injective _)

theorem smooth (r : readings l n) : ContDiff ℝ ∞ r.val :=
  Poly.smooth (finite_degree l n r.property)

variable [TopologicalSpace S]

theorem continuous_point (t : Continuous l) (q : readings l n →ₗ[ℝ] ℂ) :
    Continuous (fun s => q (point l n s)) := by
  apply q.continuous_of_finiteDimensional.comp
  apply Continuous.subtype_mk
  exact continuous_pi fun y => (continuous_ofReal.comp (t.clm_apply continuous_const)).pow _

end QINilpotent.PaperII.ShortDirectional
