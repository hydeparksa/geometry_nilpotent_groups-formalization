module

public import QINilpotent.PaperI.LoopEquations.Paid
public import QINilpotent.PaperI.LoopWeighted.Integrated

/-! Cost of the quadratic part of the marked equation, using measured coordinates only. -/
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

variable {σ : DyadicLaw G} {p : ι → ℝ} {c : Coordinates T ι}
    (m : Measured σ R c p) (x : U) {u d : ℝ}

include m in
theorem Measured.boxes {B : Set G} (hB : IsCompact B) :
    Priced μ B c p (fun n g => R.f (σ.act n g)) :=
  fun i => ⟨_,m i B hB,fun _ _ _ => R.row_ae _ _⟩

variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsFiniteMeasureOnCompacts ν]
    [MeasurableSpace L]

include m in
theorem paid_quadratic
    (pair : ∀ i j, T.T (c.e i) (c.e j) x ≠ 0 → p i + p j ≤ u) (hd : u < d) :
    Paid e ν σ μ d (fun g ω => T.T (R.f g ω) (R.f g ω) x) := by
  let b := R.first.triple R.first (Varies.fixed x) T
  have hh : BoxCost u (sample σ b.field) := by
    intro B hB
    have hc := m.boxes hB
    let l := T.T.compr₂ (LinearMap.applyₗ x)
    refine (hc.pair hc l ?_ ?_ pair).cost (fun _ _ _ => b.ae _)
    · exact fun _ hx _ => T.mem_first.mp (T.common_le_first hx) _ _
    exact fun _ hy _ => T.middle_zero hy _ _
  exact .of_varies b ((hh.weak ν (e := e) (sample_cont σ b.continuous)).strict _ hd).high

end QINilpotent.PaperI.Loops
