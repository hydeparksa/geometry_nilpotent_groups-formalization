module

public import QINilpotent.PaperI.UpperHeat.Time

/-! Closure of the two cases of the clock. The same trial can be used above and below the least feasible height. -/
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
universe w
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype κ] [Fintype Λ]
    {c : ℕ} (F : Geometry.Free.Model V c) (v : Basis (Axis ι κ Λ) ℝ V)
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))
    (FR : Heat.Input.{0,w}) [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    {P : Plan A τ κ Λ} {δ q d : ℝ} (B : IntegralList ι κ Λ δ q)
    {u : Dual ℝ U → F.G → Hilbert μ} {S : Action F.G (Hilbert μ)}
    {σ : DyadicLaw F.G} (sys : Comparison S F.e (fun j => F.i (v j)) P.mark T τ u)
    (raw : RawRows F.e (fun j => F.i (v j)) u)
    (list : Letters σ F.e (fun j => F.i (v j)) (scale δ q))
    (W : Trial P (infima F.e (fun j => F.i (v j)) u) δ q d)
include hν FR B W sys raw list
local notation "∂₀" => letter F.H v
local notation "M₀" => observe ν σ F.e d sys.R.third
local notation "read₀" => sys.R.source F.e ν σ
local notation "Good₀" => High (Square μ) (ν.map F.e.exp.symm)

theorem Trial.heat (a : P.mixed = false) : Good₀ M₀ := by
  rcases lt_or_ge (2+W.u) d with high|low
  · exact W.ordinary_heat F v hν FR B sys raw list a high
  obtain ⟨_,small,room⟩ := W.time.resolve_left (not_lt.mpr low)
  obtain ⟨β,D⟩ := W.slopes F.H v sys raw list hν a small low
  exact W.closure F v hν FR B sys raw list a D.poly
    (W.drift_time F.H v sys raw list hν a small room D)

theorem Trial.improvement [Nonempty ι] (ex : Excluded A S u) :
    Returned P (infima F.e (fun j => F.i (v j)) u) δ q d := by
  apply W.returned F.H v sys raw list hν ex
  apply W.readings F.H v sys raw list hν
  cases a : P.mixed with
  | false => exact W.heat F v hν FR B sys raw list a
  | true => exact W.mixed F.H v sys raw list hν a

end QINilpotent.PaperI.Upper
