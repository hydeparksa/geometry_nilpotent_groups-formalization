module

public import QINilpotent.PaperI.TransportMetric.Action
public import QINilpotent.PaperI.TransportMonic.Commute

/-! Paper I, Proposition commute. The two equal-length relations and exclusion on a common list suffice for a pair of forms. The lists may vary with the pair. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Representatives T E)
    {d : U} (h : Definite T d)
variable [FiniteDimensional ℝ E]
variable {L' : Type*} {ρ : L' → Module.End ℝ U}

namespace Representatives

theorem conclusion (a : Compatible T ρ) (hc : P.Commutes h) :
    (∃ (n : ℕ) (F : Frame T (Fin n)), F.d = d) ∧ ∀ l x, ρ l x ∈ radical T := by
  obtain ⟨n,F,eq⟩ := P.frame h hc
  exact ⟨⟨n,F,eq⟩,F.regular_action a (eq.symm ▸ h)⟩

open FiniteType ComplexPair Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α κ : Type*} {H : Stratified e δ i c} {v : Basis α ℝ V}
    {I Y : α} {x y : Family e μ}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν]

theorem commute [Finite α] {s r : U} (hs : s ∈ T.first)
    {K : E →ₗ[ℝ] Family e μ} {J : α}
    (sys : Edges H v ν K Y) (ex : Excludes H v ν K Y)
    (left : Intertwines H v ν K Y I (P.row h s)) (right : Intertwines H v ν K Y J (P.row h r)) :
    Commute (P.row h s) (P.row h r) := by
  obtain ⟨n,b,q,eig⟩ := P.single_basis h hs
  exact sys.commute ex left right b q eig

end Representatives

end QINilpotent.PaperI.Transport
