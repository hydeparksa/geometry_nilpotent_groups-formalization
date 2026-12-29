module

public import QINilpotent.PaperI.AuditReturn.Theorem
public import QINilpotent.PaperI.AreaHigh.Theorem

/-! Paper I §4, le:affine. The standing assumptions on the velocities suffice for the initial box estimate and regularity. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    [MeasurableSpace L] [BorelSpace L] [IsAddHaarMeasure (ν.map e.exp.symm)]
    [IsInvInvariant ν] [Fintype ι]
    (H : Stratified e δ i c) (v : Basis ι ℝ V)
    (l : Letters σ e (fun j => i (v j)) a)
    (hS : S.Strong) (P : Spatial S)
    (add : Scaling.Additive S f)
    (vel : ∀ j, Areas.Velocity e S (i (v j)) f (α j))
    (mom : ∀ j, PolyMoments μ (α j))

open Areas

include H l hS P add vel mom in
theorem le_affine (hs : 0 < s) :
    let hf := continuous_increment H v hS add vel
    (∀ j, Alternative ν σ hS (stratifiedLaw H) (i (v j))
      (paired ν (normalised σ s f) (normalised_cont σ s hf))) →
    ∃ A : ι → ℕ → Hilbert μ, AffineEstimate H v ν σ hS (normalised σ s f)
      (normalised_cont σ s hf) A := by
  intro hf hd
  obtain ⟨k,hk⟩ := (Set.finite_range a).bddAbove
  have old := initial_cost H v l P hS add vel mom
    (fun j => hk (Set.mem_range_self j))
  obtain ⟨_,_,r⟩ := l.shrinks H v
  exact affine H v hS P r hs hf add old hd

end QINilpotent.PaperI.Returns
