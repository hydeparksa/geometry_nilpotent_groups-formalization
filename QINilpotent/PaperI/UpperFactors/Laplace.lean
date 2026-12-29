module

public import QINilpotent.PaperI.UpperFactors.Commutator

/-! Cancellation of the clock reading against the sum of spatial squares, preserving the commutator drift. -/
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
include H sys raw list W hν
local notation "∂₀" => letter H v
local notation "M₀" => observe ν σ e d sys.R.third
local notation "read₀" => sys.R.source e ν σ
local notation "Good₀" => High (Square μ) (ν.map e.exp.symm)
variable {β : ι → Hilbert μ} (hp : ∀ i, PolyMoments μ (β i))
local notation "comm₁" => combine hp (W.comm_moments H v sys raw list (ν := ν))
local notation "sum₁" => combine hp (W.x_moments H v sys raw list (ν := ν))

theorem Trial.laplace (a : P.mixed = false)
    (time : Good₀ ((∂₀ .clock M₀ - atHeight (d-2) (read₀ (τ.flip P.y))) - sum₁)) :
    Good₀ ((∂₀ .clock M₀ - comm₁) +
      ∑ j : ι, ∂₀ (.space (some j)) (∂₀ (.space (some j)) M₀)) := by
  have E := (time.sub (squareCosts μ) (W.replace H v sys raw list hν hp)).add (squareCosts μ)
    (High.sum (squareCosts μ) Finset.univ fun j _ => W.xx H v sys raw list hν j)
  have he : τ.flip P.y = -∑ j, A.p j := LinearMap.ext fun x => by
    rw [LinearMap.flip_apply,LinearMap.neg_apply,LinearMap.sum_apply]
    exact (P.heat a).2 x
  have cancel (t l b c : Family e μ) : t - -l - b + (c - l) = t - b + c := by abel
  rw [sub_sub_sub_cancel_right,he,map_neg,_root_.map_sum,atHeight_neg,atHeight_sum,
    Finset.sum_sub_distrib,cancel] at E
  exact E

end QINilpotent.PaperI.Upper
