module

public import QINilpotent.PaperI.UpperFactors.MomentRows

/-! Each first coordinate can be read as a commutator. Its sign is fixed by the order of the two short derivatives. -/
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
local notation "comm₀" => fun j : ι =>
  ∂₀ (Axis.space (some j)) (∂₀ (Axis.space none) M₀) - ∂₀ (Axis.space none) (∂₀ (Axis.space (some j)) M₀)
local notation "row₀" => fun j : ι => atHeight (d-2) (read₀ (A.x j))

omit hν [ν.IsInvInvariant] [BorelSpace L] in
theorem Trial.comm_moments (j : ι) : Moments ((comm₀) j) :=
  ((W.central_moments H v sys raw list (ν := ν) (Axis.space none)).derivative
      (stratifiedLaw H) (i (v (Axis.space (some j))))).sub
    ((W.central_moments H v sys raw list (Axis.space (some j))).derivative
      (stratifiedLaw H) (i (v (Axis.space none))))

omit hν [ν.IsMulRightInvariant] [ν.IsInvInvariant] [BorelSpace L] [SFinite ν]
    [FiniteDimensional ℝ U] in
theorem Trial.x_moments (j : ι) : Moments ((row₀) j) :=
  (W.first_moments H v sys raw list (ν := ν) (A.x j)).height _

theorem Trial.commutator (j : ι) : Good₀ ((comm₀) j - (row₀) j) := by
  have E := (W.passive_short H v sys raw list hν (some j)).sub (squareCosts μ)
    (W.px H v sys raw list hν j)
  rw [← sub_sub] at E
  exact E

theorem Trial.replace {β : ι → Hilbert μ} (hp : ∀ i, PolyMoments μ (β i)) :
    Good₀ (combine hp (W.comm_moments H v sys raw list (ν := ν)) -
      combine hp (W.x_moments H v sys raw list (ν := ν))) :=
  combine_high hp (W.comm_moments H v sys raw list (ν := ν))
    (W.x_moments H v sys raw list (ν := ν)) (W.commutator H v sys raw list hν)

end QINilpotent.PaperI.Upper
