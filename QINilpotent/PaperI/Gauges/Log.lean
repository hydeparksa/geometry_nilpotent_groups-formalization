module

public import QINilpotent.PaperI.PolynomialMoments.Gauge

/-! Admissible gauges in logarithmic coordinates, with the bounds of eq:poly. -/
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

structure Gauge (e : ExpChart G L) (T : Spatial S) (x : Ω → M) : Prop where
  poly : PolyMoments μ x
  deriv : ∀ a : L, ∃ v : Ω → M, PolyMoments μ v ∧
    Rate μ (fun t ω => x (T.shift (e.exp (t • a)) ω)) x v

namespace Gauge

omit [FiniteDimensional ℝ M] in
theorem congr (h : Gauge e T x) (eq : x =ᵐ[μ] y) : Gauge e T y := by
  refine ⟨h.poly.congr eq,fun a => ?_⟩
  obtain ⟨v,hv,r⟩ := h.deriv a
  exact ⟨v,hv,r.congr (fun t => (T.mp _).quasiMeasurePreserving.ae_eq_comp eq) eq (ae_eq_refl _)⟩

variable [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ M] in
theorem const (a : M) : Gauge e T (fun _ => a) :=
  ⟨.const _,fun _ => ⟨_,.const _,.fixed (.const _)⟩⟩

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ W] in
theorem pair (h : Gauge e T x) (k : Gauge e T w) : Gauge e T (fun ω => (x ω,w ω)) := by
  refine ⟨h.poly.pair k.poly,fun a => ?_⟩
  obtain ⟨v,hv,r⟩ := h.deriv a
  obtain ⟨u,hu,s⟩ := k.deriv a
  exact ⟨_,hv.pair hu,r.pair s⟩

omit [FiniteDimensional ℝ W] in
theorem map (h : Gauge e T x) {A : M → W} (p : PolynomialMap A) :
    Gauge e T (fun ω => A (x ω)) := by
  refine ⟨h.poly.poly p,fun a => ?_⟩
  obtain ⟨v,hv,r⟩ := h.deriv a
  have hd : PolynomialMap (fun x : M × M => fderiv ℝ A x.1 x.2) :=
    poly_differential p (.linear (LinearMap.fst ℝ M M)) (.linear (LinearMap.snd ℝ M M))
  exact ⟨_,(h.poly.pair hv).poly hd,r.poly p⟩

end Gauge

end QINilpotent.PaperI.Scaling
