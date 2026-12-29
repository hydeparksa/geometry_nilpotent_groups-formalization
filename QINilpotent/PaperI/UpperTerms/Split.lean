module

public import QINilpotent.PaperI.UpperTerms.Area

/-! When the smaller space pairs trivially with the larger, the full area splits into three products of controlled costs. -/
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
variable {τ : U →ₗ[ℝ] Dual ℝ U} {M N : Submodule ℝ U}
    (skew : ∀ x y, τ x y = -τ y x) (mn : M ≤ N) (zero : M ≤ orth τ N)

noncomputable def inward (M : Submodule ℝ U) : U →ₗ[ℝ] U := LinearMap.id - outside M

omit [FiniteDimensional ℝ U] in
include skew mn zero in
theorem split (x y : U) : τ x y =
    τ (inward M x) (outside N y) + τ (outside M x) (outside M y) +
    τ (outside N x) (inward M y) := by
  have h := mem_orth.mp (zero (inside M x)) _ (inside N y)
  have k := mem_orth.mp (perp_swap skew zero (inside N x)) _ (inside M y)
  have e := mem_orth.mp (zero (inside M x)) _ (mn (inside M y))
  simp only [inward,LinearMap.sub_apply,LinearMap.id_apply,map_sub] at h k e ⊢
  linear_combination h + k - e

include I E t law hν ha le skew mn zero in
theorem area_split
    (p : Bound R e σ X a (inward M) s)
    (m : Bound R e σ X a (outside M) r)
    (n : Bound R e σ X a (outside N) b)
    (lt : s+b < d) (lt' : r+r < d) :
    Paid e ν σ μ (d-a) (fun g ω => τ (R.f g ω) (B.v (R.P.shift g ω))) := by
  have h := area I E t law hν ha le τ p n lt
  have k := area I E t law hν ha le τ m m lt'
  have j := area I E t law hν ha le τ n p ((add_comm _ _).trans_lt lt)
  exact ((h.add k).add j).congr fun _ _ => (split skew mn zero _ _).symm

end QINilpotent.PaperI.Upper
