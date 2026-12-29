module

public import QINilpotent.PaperI.UpperPreliminary.Second
public import QINilpotent.PaperI.UpperPreliminary.Half

/-! The drift is fixed on the whole free list and is independent of scale. Its error has a strict positive saving on the clock. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Dual ℝ U → G → Hilbert μ} {X : Axis ι κ Λ → L}
    {P : Plan A τ κ Λ} {δ q d s : ℝ} {S : Action G (Hilbert μ)}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {Δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [Fintype κ] [Fintype Λ]
    (H : Stratified e Δ i c) (v : Basis (Axis ι κ Λ) ℝ V)
    {σ : DyadicLaw G} (sys : Comparison S e (fun j => i (v j)) P.mark T τ u)
    (raw : RawRows e (fun j => i (v j)) u)
    (list : Letters σ e (fun j => i (v j)) (scale δ q))
    (W : Trial P (infima e (fun j => i (v j)) u) δ q d)
variable [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [SFinite ν] [FiniteDimensional ℝ U]


structure Slopes (R : Potential S T) (A : Diagonal T ι) (e : ExpChart G L) (Y : L)
    (s : ℝ) (β : ι → Hilbert μ) : Prop where
  poly : ∀ j, PolyMoments μ (β j)
  fixed : ∀ j g, S.T g (β j) = β j
  growth : ∀ j, ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ r : ℝ, 1 ≤ r → ∀ t : ℝ, |t| ≤ r →
    Areas.Bound (fun p => K p * r^(s/2)) ((R.second (A.e j)).field (e.exp (t • Y)) - t • β j)

include H sys raw list W hν in
theorem Trial.slopes (a : P.mixed = false) (small : W.v < 1) (low : d ≤ 2+W.u) :
    ∃ β, Slopes sys.R A e (i (v .clock)) W.slope β := by
  have pos : 0 < W.slope := by linarith [(W.space small).1,W.pos,W.uv]
  have sp (j : ι) := Returns.drift_power hν H v list (sys.R.second (A.e j)).continuous
    sys.R.P .clock pos (W.space small).2
    (fun _ hb => W.old_second H v sys raw list a small _ hb)
    (W.defect H v sys raw list a small _)
    (high_bounded (W.second_high H v sys raw list hν small low j))
  choose β hp hf hg using sp
  exact ⟨β,hp,hf,hg⟩

end QINilpotent.PaperI.Upper
