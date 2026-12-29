module

public import QINilpotent.PaperI.UpperTerms.Passive

/-! The exact error comparison with the alternating form on a passive letter. The interval area is separated for use at both lengths. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {X : L} {a d : ℝ} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B : Coefficients Ω U}
    (I : Letter e σ S X a) (E : Equations R e X B)
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    [ν.IsInvInvariant] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [FiniteDimensional ℝ U] {s r b : ℝ}
    (ha : 0 < a) (le : a ≤ d)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Diagonal T ι)
    {τ : U →ₗ[ℝ] Dual ℝ U} (j : Loops.SplitLinear μ T B 0 τ)

include I E t law hν ha j in
theorem passive_paid
    (rows : ∀ i, RowBound R e σ X a (A.coordinates.r i) (passiveCost i))
    (short : a ≤ 1) (high : 11/6 < d) (hi : B.i ∈ T.first)
    (k : ∀ g, R.k B.i g =ᵐ[μ] 0)
    (ar : Paid e ν σ μ (d-a) (fun g ω => τ (R.f g ω) (B.v (R.P.shift g ω)))) :
    Paid e ν σ μ (d-a)
      (fun g ω => R.main B.i g ω + R.error B g ω - τ (R.f g ω) B.i) := by
  have fixed := R.shift_paid t law hν E.fixed (show 0 ≤ d-a by linarith)
  have lower := lower_sum (ν := ν) (e := e) A E (s := 1/3)
    (fun i => (rows (.inl i)).box) (show (1:ℝ)/3 < d-a by linarith)
  have cubic := passive_cubic (ν := ν) I E law ha A rows short high
  have quad := passive_quadratic (ν := ν) A rows short high B.i hi
  refine Loops.paid_congr
    ((((fixed.add lower).add (ar.mul (1/2))).add (cubic.mul (1/3))).add (quad.mul (1/2))) ?_
  intro g
  filter_upwards [k g,(R.P.mp g).quasiMeasurePreserving.ae (linear_expansion A j)] with ω hk hω
  simp only [Potential.main,Potential.error,hk,Pi.zero_apply,hω]
  ring

include I E t law hν ha j in
theorem passive_first
    (rows : ∀ i, RowBound R e σ X a (A.coordinates.r i) (passiveCost i))
    (short : a ≤ 1) (high : 11/6 < d) (hi : B.i ∈ T.first)
    (k : ∀ g, R.k B.i g =ᵐ[μ] 0)
    (ar : Paid e ν σ μ (d-a) (fun g ω => τ (R.f g ω) (B.v (R.P.shift g ω)))) :
    High (Square μ) (ν.map e.exp.symm)
      (Estimates.D law X (observe ν σ e d R.third) -
        atHeight (d-a) (R.source e ν σ (τ.flip B.i))) := by
  rw [observe_derivative ν σ law I R.third ((R.main_varies B.i).add E.error) E.dM,R.at_source]
  exact Loops.paid_sub _ _ (passive_paid I E t law hν ha A j rows short high hi k ar)

end QINilpotent.PaperI.Upper
