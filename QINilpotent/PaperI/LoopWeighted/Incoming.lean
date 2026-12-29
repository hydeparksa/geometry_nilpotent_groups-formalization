module

public import QINilpotent.PaperI.LoopWeighted.Box
public import QINilpotent.PaperI.LoopWeighted.Triple
public import QINilpotent.PaperI.LoopRows.Theorem

/-! The change of base for E is controlled by the three-weight sums and the incoming first value paired with a fresh unmarked second increment. -/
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
variable {σ : DyadicLaw G} {a d u : ℝ} {p q : ι → ℝ} {c : Coordinates T ι}
    {B : Set G}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable (h : Equations R e X A) (I : Letter e σ S X a) (m : Measured σ R c p)

variable (hd : ∀ i j k, T.T (c.e i) (c.e j) (c.e k) ≠ 0 → p i + p j + p k ≤ d)
include m hd

include I in
theorem endpoint_cost (hB : IsCompact B) :
    CostOn (B ×ˢ Icc (0:ℝ) 1) d (fun n z =>
      (endpoint_varies R (σ.act n z.1)).field
        (σ.act n z.1 * e.exp (((2^n:ℝ)^a*z.2) • X))) := by
  refine ((m.incoming hB).endpoint (m.fresh I B) hd).cost ?_
  intro n z _
  let g := σ.act (n:ℤ) z.1
  let y := e.exp (((2^n:ℝ)^a*z.2) • X)
  refine ((endpoint_varies R g).ae (g*y)).trans ?_
  filter_upwards [R.add g y] with ω hb
  rw [endpoint,hb,add_sub_cancel_left]
  rfl

include I in
theorem incoming_cost [IsTopologicalGroup G] (hk : ∀ i, ArmCost (q i) (K₀ h (c.e i)))
    (hs : ∀ i, p i + a*q i ≤ d) : IncomingCost e σ S X a d (E c h) := by
  intro B hB
  have hf (i : ι) := ((m i B hB).incoming.product
    ((hk i).fresh I.nonneg R.P B (fun n g => σ.act n g))).raise (hs i)
  refine ((endpoint_cost I m hd hB).add (CostOn.sum Finset.univ (fun i _ => hf i))).congr ?_
  intro n z _
  exact (einc c h _ _).symm

end QINilpotent.PaperI.Loops
