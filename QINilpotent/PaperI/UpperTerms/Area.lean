module

public import QINilpotent.PaperI.UpperPassive.Hidden
public import QINilpotent.PaperI.LoopEquations.Pair
public import QINilpotent.PaperI.OrderedPaid.Terms

/-! The cost of a bilinear area with two separately controlled linear projections. -/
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

def Bound (R : Potential S T) (e : ExpChart G L) (σ : DyadicLaw G) (X : L)
    (a : ℝ) (P : U →ₗ[ℝ] U) (s : ℝ) : Prop :=
  ∀ l : Dual ℝ U, RowBound R e σ X a (l.comp P) s

include I E t law hν ha le in
theorem area (τ : U →ₗ[ℝ] Dual ℝ U) {P Q : U →ₗ[ℝ] U}
    (p : Bound R e σ X a P s) (q : Bound R e σ X a Q r) (lt : s+r < d) :
    Paid e ν σ μ (d-a) (fun g ω => τ (P (R.f g ω)) (Q (B.v (R.P.shift g ω)))) := by
  let v := finBasis ℝ U
  have term (j) := (p (v.coord j)).area I E t law hν (q (τ (v j))) ha le lt
  refine (Paid.all term).congr fun g ω => ?_
  let y := Q (B.v (R.P.shift g ω))
  simpa only [_root_.map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul,Basis.coord_apply,
    LinearMap.flip_apply,LinearMap.comp_apply,y] using congrArg (τ.flip y) (v.sum_repr (P (R.f g ω)))

end QINilpotent.PaperI.Upper
