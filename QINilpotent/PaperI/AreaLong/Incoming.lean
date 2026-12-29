module

public import QINilpotent.PaperI.AreaLong.Passive
public import QINilpotent.PaperI.AreaOscillation.Power

/-! An incoming regular coordinate can be paired with the second increment. On a passive first slot the increment is identically zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Exterior.Long
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers Loops
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Ordered.Diagonal T ι)
    {s a b : ℝ}

variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y Z : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B B' : Coefficients Ω U} {σ : DyadicLaw G}
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    {y z : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsFiniteMeasureOnCompacts ν]
    [MeasurableSpace L]
variable [IsTopologicalGroup G] [SFinite ν] [ν.IsMulRightInvariant]
    (law : smoothLaw e)
    (m : Loops.Measured σ R A.coordinates (weight s)) (hf : Boxes μ σ (2*s) R.f)
    (hs : 3 < s) (ha : a = s + 1)

include law m hf hs

theorem density_paid (I : Letter e σ S Y b) (h : Equations R e Y B)
    (terms : SplitLinear μ T B y τ)
    (hb : 0 < b) (hl : b < budget s) {d : ℝ} (hd : budget s - b < d)
    (second : ∀ i, ArmCost (secondCost s / b) (K₀ h (A.e i))) :
    Paid e ν σ μ d (Loops.density A.coordinates R B) := by
  let q : ι ⊕ ι → ℝ := Sum.elim (fun _ => secondCost s / b) (fun _ => 0)
  have hk (j : ι ⊕ ι) : ArmCost (q j) (K₀ h (A.coordinates.e j)) := by
    rcases j with j|j
    · exact second j
    exact passive_arm h terms (A.s_mem j)
  have he (j : ι ⊕ ι) : weight s j + b*q j ≤ budget s := by
    rcases j with j|j
    · change xcost s + b * (secondCost s / b) ≤ _
      rw [mul_div_cancel₀ _ hb.ne',secondCost,add_sub_cancel]
    change pcost s + b * 0 ≤ _
    unfold pcost budget
    linarith
  have hc := incoming_cost h I m (triple A hs) hk he
  have r := density_varies A.coordinates h
  have line := hc.line I r.continuous (density_box h hf (by linarith) A.coordinates) hb hl
  exact .of_varies r (line.strict ν law (sample_cont σ r.continuous) hd _).high

include ha

theorem horizontal_paid (I : Letter e σ S Y a) (h : Equations R e Y B)
    (terms : SplitLinear μ T B y τ) :
    Paid e ν σ μ s (Loops.density A.coordinates R B) := by
  have hp : 0 < a := by linarith
  refine density_paid A law m hf hs I h terms hp (by unfold budget; linarith)
    (by unfold budget; linarith) ?_
  intro j
  refine unmarked_cost h I m _ ?_ hf (by linarith) hp ?_
  · intro l k ne
    rw [term A s j l k ne]
    unfold secondCost budget xcost pcost
    linarith
  unfold secondCost budget xcost
  linarith

theorem vertical_paid (J : Letter e σ S Z (2*s)) (h : Equations R e Z B')
    (terms : SplitLinear μ T B' z τ) (zero : B'.i = 0)
    (second : ∀ i, RayPower e (fun x p => size p ((R.second (A.e i)).field x)) Z
      (secondCost s / (2*s))) :
    Paid e ν σ μ (a-s) (Loops.density A.coordinates R B') := by
  refine density_paid A law m hf hs J h terms (by linarith) (by unfold budget; linarith)
    (by unfold budget; linarith) ?_
  intro j
  rw [funext (zero_mark h (A.e j) zero)]
  exact ray_arm (R.second _).regular (second j)

end QINilpotent.PaperI.Exterior.Long
