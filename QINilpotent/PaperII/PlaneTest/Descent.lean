module

public import QINilpotent.PaperII.PlaneTest.Exchange

/-! Descent of every Borel projection event through the rank drop. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {F : U → V →L[ℝ] V}
variable {f : E → V} {k : ℝ≥0} {α β : Form V d}
    [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    {K : Set (V →L[ℝ] V)}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure E} [IsAddHaarMeasure μ]
namespace Chart
variable (h : Chart J R B P F)
include h

omit [MeasurableSpace V] [BorelSpace V] in
theorem descend (a : A ∈ MatrixGroup.principal J) (m : MeasurableSet K) :
    ∃ H : Set (V →L[ℝ] V), MeasurableSet H ∧ ∀ S : Submodule ℝ V, (∃ u, push A S = push (F u) R) →
      ((push P (push A S)).starProjection ∈ H ↔ S.starProjection ∈ K) := by
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  obtain ⟨g,_,rfl⟩ := principal_sub J a
  let q (u : U) := (push (operator g⁻¹ * F u) R).starProjection
  let p (u : U) := (push P (push (F u) R)).starProjection
  have c : Measurable q := measurable_push (continuous_const.mul h.continuous) R
  refine ⟨p '' (q ⁻¹' K),h.projected.measurableSet_image' (m.preimage c),?_⟩
  rintro S ⟨u,t⟩
  have e : q u = S.starProjection := by
    unfold q
    rw [push_mul,← t,← push_mul,inv_op,push_one]
  rw [t]
  change p u ∈ p '' (q ⁻¹' K) ↔ _
  rw [← e]
  constructor
  · rintro ⟨v,k,s⟩
    rw [← h.projected.injective s]
    exact k
  exact fun k => ⟨u,k,rfl⟩

end Chart

end QINilpotent.PaperII.PlaneTest
