module

public import QINilpotent.PaperI.OrderedPaid.Terms
public import QINilpotent.PaperI.LoopSecond.Observation

/-! The paid parts in the first reading and in the interior of the
ordered Hessian. The length of the marked arm is arbitrary here. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U κ : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype κ] (b : Coordinates T κ)
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : DyadicLaw G} {X : L} {a d : ℝ} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {B : Coefficients Ω U}
    (I : Letter e σ S X a) (E : Equations R e X B)
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    [ν.IsInvInvariant] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {p : κ → ℝ} (cost : ∀ j, RowBound R e σ X a (b.r j) (p j))
    (ha : 0 < a) (le : a ≤ d)

variable [FiniteDimensional ℝ U]

include I E t law hν cost ha le

theorem first_paid (x : U) (active : ∀ i j, T.T x (b.e i) (b.e j) ≠ 0 → p i + p j < d) :
    High (Square μ) (ν.map e.exp.symm)
      (D law X (observe ν σ e d (R.second x)) -
        atHeight (d-a) (R.source e ν σ (slot T x B.i))) := by
  have area := right_paid b I E t law hν cost ha le x active
  have lower := R.shift_paid t law hν (E.lower x) (sub_nonneg.mpr le)
  rw [second_observation I E x ν law, R.at_source]
  change High _ _ (_ + _ - observe ν σ e (d-a) (R.first.map ((T.T x).flip B.i)))
  rw [add_sub_cancel_right]
  apply Paid.observe_high
  apply (lower.add (area.mul (1/2))).congr
  intro g ω
  simp only [unmarked,map_smul,smul_eq_mul]

omit [FiniteDimensional ℝ U] in
theorem interior_paid (x : U) (active : ∀ i j, T.T (b.e i) (b.e j) x ≠ 0 → p i + p j < d) :
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e (d-a) (E.interior x) +
        atHeight (d-a) (R.source e ν σ (slot T x B.i))) := by
  have area := middle_paid b I E t law hν cost ha le x active
  have lower := R.shift_paid t law hν (E.lower x) (sub_nonneg.mpr le)
  let w := R.first.map (slot T x B.i)
  rw [R.at_source, ← observe_add ν σ e _ (E.interior x) w ((E.interior x).add w)
    (fun _ => ae_eq_refl _)]
  apply Paid.observe_high
  apply (area.sub lower).congr
  intro g ω
  simp only [Potential.interior,slot_apply]
  ring

end Ordered

end QINilpotent.PaperI
