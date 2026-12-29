module

public import QINilpotent.PaperI.LoopSecond.High

/-! The first equation for a second increment at height zero. A strict pair bound makes the whole unmarked error replaceable. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

variable {σ : DyadicLaw G} {a d u : ℝ} (I : Letter e σ S X a)
    (h : Equations R e X A) (x : U)
variable {c : Coordinates T ι} {p : ι → ℝ} (m : Measured σ R c p)
    (hf : Boxes μ σ u R.f) (hu : 0 ≤ u) (ha : 0 < a)

omit [FiniteDimensional ℝ U] in
theorem pair_margin {r : ℝ} (hr : r < d)
    (pair : ∀ i j, T.T x (c.e i) (c.e j) ≠ 0 → p i + p j < d) :
    ∃ b : ℝ, r < b ∧ b < d ∧ ∀ i j, T.T x (c.e i) (c.e j) ≠ 0 → p i + p j ≤ b := by
  have hh : ∀ᶠ b : ℝ in 𝓝[<] d, ∀ i j, T.T x (c.e i) (c.e j) ≠ 0 → p i + p j ≤ b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : T.T x (c.e i) (c.e j) = 0
    · exact Eventually.of_forall fun _ k => (k h).elim
    have hi : ∀ᶠ b : ℝ in 𝓝[<] d, p i + p j < b := mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (pair _ _ h))
    exact hi.mono fun _ he _ => he.le
  have hr' : ∀ᶠ b : ℝ in 𝓝[<] d, r < b := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)
  have hd : ∀ᶠ b : ℝ in 𝓝[<] d, b < d := self_mem_nhdsWithin
  exact (hr'.and (hd.and hh)).exists

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))
include I h x m hf hu ha t law hν

theorem second_replacement
    (pair : ∀ i j, T.T x (c.e i) (c.e j) ≠ 0 → p i + p j < a) :
    Tested (Square μ) (ν.map e.exp.symm) 1
      (Estimates.D law X (observe ν σ e a (R.second x)) -
        observe ν σ e 0 (R.first.map ((T.T x).flip A.i))) := by
  obtain ⟨b,hb,hb',hs⟩ := pair_margin x ha pair
  have hh := (unmarked_incoming h I m x hs).tested t law hν I (unmarked_varies h x).continuous
    (unmarked_box h hf hu x) hb hb'
  rw [second_observation I h x ν law,sub_self,add_sub_cancel_right]
  have zero (u : Family e μ) : atHeight 0 u = u := by funext n; simp [atHeight]
  rw [observe,zero]
  exact hh

end QINilpotent.PaperI.Loops
