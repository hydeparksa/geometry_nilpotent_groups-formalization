module

public import QINilpotent.PaperI.AuditGauge.Weak
public import QINilpotent.PaperI.Gauges.Directions

/-! The admissible weak logarithms of §2. The integration by parts identity is imposed separately in each direction and on each scalar row. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {T : Spatial S} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {x : Ω → M} {v : L → Ω → M} {a : L} {p q : Values M (Hilbert μ)}

structure WeakLog (S : Action G (Hilbert μ)) (e : ExpChart G L)
    (x : Ω → M) (v : L → Ω → M) : Prop where
  poly : PolyMoments μ x
  deriv : ∀ a, PolyMoments μ (v a)
  ibp : ∀ a (l : Dual ℝ M) (u : Hilbert μ), S.Smooth e u →
    (∫ ω, l (v a ω) * u ω ∂μ) = -(∫ ω, l (x ω) * S.D e a u ω ∂μ)

theorem row_expectation (h : Realises p x) (l : Dual ℝ M) (u : Hilbert μ) :
    (∫ ω, l (x ω) * u ω ∂μ) = ⟪p l,u⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h l] with ω eq
  rw [Real.inner_apply,eq]

theorem WeakLog.row (h : WeakLog S e x v) (hp : Realises p x) (hq : Realises q (v a))
    (l : Dual ℝ M) : S.WeakD e a (p l) (q l) := by
  intro u hu
  rw [← row_expectation hp,← row_expectation hq]
  exact h.ibp a l u hu

variable [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] (law : smoothLaw e)

include law in
theorem Gauge.weak (h : Gauge e T x) : ∃ v, WeakLog S e x v := by
  choose v hv hr using h.deriv
  refine ⟨v,h.poly,hv,?_⟩
  intro a l u hu
  obtain ⟨p,hp⟩ := (realise x (fun f => h.poly.all.linear f 2 (by simp))).exists
  obtain ⟨q,hq⟩ := (realise (v a) (fun f => (hv a).all.linear f 2 (by simp))).exists
  rw [row_expectation hq,row_expectation hp]
  exact (gauge_graph hp hq (hr a) l).weak law _ hu

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] (strong : S.Strong)
include law strong

theorem WeakLog.rate (h : WeakLog S e x v) (T : Spatial S) (a : L) :
    Rate μ (fun t ω => x (T.shift (e.exp (t • a)) ω)) x (v a) := by
  obtain ⟨p,hp⟩ := (realise x (fun f => h.poly.all.linear f 2 (by simp))).exists
  obtain ⟨q,hq⟩ := (realise (v a) (fun f => (h.deriv a).all.linear f 2 (by simp))).exists
  have ep := (rep_real p).unique hp
  have eq := (rep_real q).unique hq
  have t := T.rate strong (fun l => (h.row hp hq l).toStrong strong law)
    (h.poly.all.congr ep.symm) ((h.deriv a).all.congr eq.symm)
  exact t.congr (fun _ => (T.mp _).quasiMeasurePreserving.ae_eq_comp ep) ep eq

theorem WeakLog.gauge (h : WeakLog S e x v) (T : Spatial S) : Gauge e T x :=
  ⟨h.poly,fun a => ⟨v a,h.deriv a,h.rate law strong T a⟩⟩

theorem gauge_iff (T : Spatial S) : Gauge e T x ↔ ∃ v, WeakLog S e x v :=
  ⟨fun h => h.weak law,fun ⟨_,h⟩ => h.gauge law strong T⟩

end QINilpotent.PaperI.Scaling
