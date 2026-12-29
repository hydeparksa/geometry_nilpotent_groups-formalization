module

public import QINilpotent.PaperI.Gauges.Operations

/-! The derivative of the logarithm in the weak and strong graph conventions. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {T : Spatial S} {M W : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {x y : Ω → M} {w : Ω → W}
variable [IsProbabilityMeasure μ]
variable {p : Values M (Hilbert μ)} {δ : L →ₗ[ℝ] Values M (Hilbert μ)}
    (strong : S.Strong) (law : smoothLaw e)

variable {a : L} {q : Values M (Hilbert μ)}

theorem gauge_graph (hp : Realises p x) (hq : Realises q y)
    (r : Rate μ (fun t ω => x (T.shift (e.exp (t • a)) ω)) x y) (l : Dual ℝ M) :
    S.HasD e a (p l) (q l) := by
  unfold Cuts.Action.HasD
  exact (r.linear l).origin (fun t => (T.apply _ (p l)).trans
    ((T.mp _).quasiMeasurePreserving.ae_eq_comp (hp l))) (hq l)

include strong in
theorem gauge_of_graph (T : Spatial S)
    (hp : PolyMoments μ (rep p)) (hd : ∀ a f, S.HasD e a (p f) (δ a f))
    (hm : ∀ a, PolyMoments μ (rep (δ a))) : Gauge e T (rep p) :=
  ⟨hp,fun a => ⟨_,hm a,T.rate strong (hd a) hp.all (hm a).all⟩⟩

end QINilpotent.PaperI.Scaling
