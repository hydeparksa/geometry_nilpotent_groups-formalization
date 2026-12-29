module

public import QINilpotent.PaperI.UpperInversion.Theorem

/-! The heat case is reduced to a single time equation. The random coefficients here belong to all finite moment spaces. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Traces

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

set_option maxHeartbeats 600000 in
theorem Trial.closure (a : P.mixed = false) {β : ι → Hilbert μ}
    (hp : ∀ i, PolyMoments μ (β i))
    (time : Good₀ ((∂₀ .clock M₀ - atHeight (d-2) (read₀ (τ.flip P.y))) -
      combine hp (W.x_moments F.H v sys raw list (ν := ν)))) :
    Good₀ M₀ :=
  B.invert F v hp (u := M₀) (W.comm_moments F.H v sys raw list) hν FR list
    sys.R.third.continuous (W.anchored F.H v sys raw list) rfl
    (W.laplace F.H v sys raw list hν hp a time) (W.none_spatial F.H v sys raw list hν)

end QINilpotent.PaperI.Upper
