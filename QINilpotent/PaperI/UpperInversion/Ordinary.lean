module

public import QINilpotent.PaperI.UpperInversion.Closure

/-! Where the time error is already negligible we can take all the coefficients to be zero. -/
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

theorem Trial.ordinary_heat (a : P.mixed = false) (lt : 2+W.u < d) : Good₀ M₀ := by
  let β := fun _ : ι => (0 : Hilbert μ)
  have hp (i) : PolyMoments μ (β i) := (Squares.zero (μ := μ)).poly 0
  refine W.closure F v hν FR B sys raw list a hp ?_
  have h := W.x_moments F.H v sys raw list (ν := ν)
  have zero : combine hp h = 0 := by
    funext n
    apply LinearMap.ext
    intro φ
    apply Lp.ext
    change _ =ᵐ[μ] ⇑(0 : Hilbert μ)
    filter_upwards [combine_ae hp h n φ] with ω he
    rw [he]
    simp [β]
  rw [zero,sub_zero]
  exact W.clock F.H v sys raw list hν le_rfl lt

end QINilpotent.PaperI.Upper
