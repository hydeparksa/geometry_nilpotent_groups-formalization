module

public import QINilpotent.PaperI.UpperAxes.Radical
public import QINilpotent.PaperI.UpperTerms.Equation

/-! The whole alternating area has the required order, including at the bottom height. Both orders of the residual product are estimated. -/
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
variable {ι κ Λ : Type} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
    {τ : U →ₗ[ℝ] Dual ℝ U} (P : Plan A τ κ Λ) {v : ℝ}

include I E t law hν ha le in
theorem Plan.area
    (upper : Bound R e σ X a (plusMap P) s)
    (lower : Bound R e σ X a (minusMap T τ) r)
    (rest : ∀ i, RowBound R e σ X a (Plan.rest (A := A) (τ := τ) i) b)
    (pass : ∀ i, RowBound R e σ X a (A.p i) v)
    (mix : s + r < d) (square : s + s < d) (gap : b + v < d) :
    Paid e ν σ μ (d-a) (fun g ω => τ (R.f g ω) (B.v (R.P.shift g ω))) := by
  have E₁ := Upper.area I E t law hν ha le τ upper lower mix
  have E₂ := Upper.area I E t law hν ha le τ lower upper (by linarith)
  have E₃ := Upper.area I E t law hν ha le τ upper upper square
  have E₄ := Paid.all fun i => (rest i).area I E t law hν (pass i) ha le gap
  have E₅ := Paid.all fun i => (pass i).area I E t law hν (rest i) ha le (by linarith : v+b < d)
  refine ((((E₁.add E₂).sub E₃).add E₄).sub E₅).congr fun g ω => ?_
  rw [P.high_pair (R.f g ω) (B.v (R.P.shift g ω)),P.radical_pair,P.radical_pair]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end QINilpotent.PaperI.Upper
