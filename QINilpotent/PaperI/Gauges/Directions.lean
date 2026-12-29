module

public import QINilpotent.PaperI.Gauges.Graph

/-! Linearity of the logarithmic derivatives follows by using smooth tests. -/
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
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]

include strong law in
omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ M] in
theorem graph_linear (v : L → Values M (Hilbert μ))
    (hv : ∀ a f, S.HasD e a (p f) (v a f)) :
    ∃ δ : L →ₗ[ℝ] Values M (Hilbert μ), ∀ a, δ a = v a := by
  refine ⟨{ toFun := v, map_add' := ?_, map_smul' := ?_ },fun _ => rfl⟩
  · intro a b
    apply LinearMap.ext
    intro f
    apply Cuts.Action.separate strong law
    intro u hu
    have hh : S.D e (a+b) u = S.D e a u + S.D e b u :=
      map_add (gradient e (fun g => S.T g u) 1) a b
    rw [LinearMap.add_apply,inner_add_left,(hv _ _).skew (hu.hasD law _),
      (hv _ _).skew (hu.hasD law _),(hv _ _).skew (hu.hasD law _),hh,inner_add_right]
    abel
  · intro t a
    apply LinearMap.ext
    intro f
    apply Cuts.Action.separate strong law
    intro u hu
    have hh : S.D e (t • a) u = t • S.D e a u :=
      map_smul (gradient e (fun g => S.T g u) 1) t a
    rw [RingHom.id_apply,LinearMap.smul_apply,real_inner_smul_left,
      (hv _ _).skew (hu.hasD law _),(hv _ _).skew (hu.hasD law _),hh,real_inner_smul_right,mul_neg]

include strong law in
theorem Gauge.graph (h : Gauge e T x) (hp : Realises p x) :
    ∃ δ : L →ₗ[ℝ] Values M (Hilbert μ),
      (∀ a f, S.HasD e a (p f) (δ a f)) ∧ ∀ a, PolyMoments μ (rep (δ a)) := by
  choose v hv hr using h.deriv
  choose q hq using fun a => (realise (v a)
    (fun f => ((hv a).all.linear f) 2 (by simp))).exists
  have hd := fun a => gauge_graph hp (hq a) (hr a)
  obtain ⟨δ,he⟩ := graph_linear strong law q hd
  refine ⟨δ,fun a f => by rw [he]; exact hd a f,fun a => ?_⟩
  rw [he]
  exact (hv a).congr ((hq a).unique (rep_real _))

end QINilpotent.PaperI.Scaling
