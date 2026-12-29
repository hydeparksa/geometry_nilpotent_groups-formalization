module

public import QINilpotent.PaperI.UpperFactors.Product

/-! Finite linear combinations with random coefficients preserve the high estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Family e μ} {x : Hilbert μ} {s d : ℝ}
variable {ι : Type*} [Fintype ι] {β : ι → Hilbert μ} {a b : ι → Family e μ}
    (hp : ∀ i, PolyMoments μ (β i))

noncomputable def combine (hp : ∀ i, PolyMoments μ (β i)) (h : ∀ i, Moments (a i)) :
    Family e μ := ∑ i, factor (hp i).all (h i)

theorem combine_ae (h : ∀ i, Moments (a i)) (n) (φ : Kernel e) :
    ∀ᵐ ω ∂μ, combine hp h n φ ω = ∑ i, β i ω * a i n φ ω := by
  simp only [combine,Finset.sum_apply,LinearMap.sum_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => factor (hp i).all (h i) n φ),
    ae_all_iff.mpr (fun i => factor_ae (hp i).all (h i) n φ)] with ω he ha
  rw [he,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => ha i

theorem combine_high [MeasurableSpace L] {ν : Measure L} (h : ∀ i, Moments (a i))
    (k : ∀ i, Moments (b i)) (test : ∀ i, High (Square μ) ν (a i - b i)) :
    High (Square μ) ν (combine hp h - combine hp k) := by
  unfold combine
  rw [← Finset.sum_sub_distrib]
  exact High.sum (squareCosts μ) _ fun i _ => by
    have hh := factor_high (hp i) ((h i).sub (k i)) (test i)
    exact (congrArg (High (Square μ) ν) (factor_sub (hp i).all (h i) (k i))).mp hh

end QINilpotent.PaperI.Upper
