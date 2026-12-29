module

public import QINilpotent.PaperI.NetTail.Likely

/-! Selection of growing word complexity and measurable good sets, also when the tests have uncountably many parameters. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P Q : ℕ → ℝ → Ω → Prop}

structure GoodSets (μ : Measure Ω) (P : ℕ → ℝ → Ω → Prop) where
  η : ℝ
  pos : 0 < η
  n : ℝ → ℕ
  grows : Tendsto n atTop atTop
  good : ℝ → Set Ω
  meas : ∀ H, MeasurableSet (good H)
  small : ∀ᶠ H : ℝ in atTop, μ.real (good H)ᶜ ≤ Real.exp (-(H^η))
  holds : ∀ H, ∀ ω ∈ good H, P (n H) H ω

theorem GoodSets.large [IsProbabilityMeasure μ] (S : GoodSets μ P) :
    ∀ᶠ H : ℝ in atTop, 1 - Real.exp (-(H^S.η)) ≤ μ.real (S.good H) := by
  filter_upwards [S.small] with H hH
  rw [measureReal_compl (S.meas H),probReal_univ] at hH
  linarith

theorem Likely.diagonal (h : Likely μ P) : Nonempty (GoodSets μ P) := by
  classical
  obtain ⟨η,he,h⟩ := h
  let ok := fun H i => μ.real {ω | ¬ P i H ω} ≤ Real.exp (-(H^η))
  let n := fun H : ℝ => Nat.findGreatest (ok H) ⌊H⌋₊
  let bad := fun H => {ω | ¬ P (n H) H ω}
  refine ⟨⟨η,he,n,?_,fun H => (toMeasurable μ (bad H))ᶜ,
    fun _ => (measurableSet_toMeasurable _ _).compl,?_,?_⟩⟩
  · apply tendsto_atTop.2
    intro i
    filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_ge_atTop i),h i] with H hb hi
    exact Nat.le_findGreatest (P := ok H) hb hi
  · filter_upwards [h 0] with H hh
    rw [compl_compl,Measure.real,measure_toMeasurable]
    exact Nat.findGreatest_spec (P := ok H) (Nat.zero_le ⌊H⌋₊) hh
  · intro H ω hω
    by_contra hb
    exact hω (subset_toMeasurable μ (bad H) hb)

end QINilpotent.PaperI.Geometry
