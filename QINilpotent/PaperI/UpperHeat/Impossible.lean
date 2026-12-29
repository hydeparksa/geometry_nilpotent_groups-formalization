module

public import QINilpotent.PaperI.UpperHeat.Theorem
public import QINilpotent.PaperI.UpperTrial.Theorem

/-! No initial system of prices survives both trials on the same rational list. -/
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
    (FR : Heat.Input.{0,w}) [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    {P : Plan A τ κ Λ} {γ : ℝ} [Nonempty ι]
    {u : Dual ℝ U → F.G → Hilbert μ} {S : Action F.G (Hilbert μ)}
    (sys : Comparison S F.e (fun j => F.i (v j)) P.mark T τ u)
    (raw : RawRows F.e (fun j => F.i (v j)) u)
include F FR sys raw

theorem impossible (ex : Excluded A S u) (hγ : γ ∈ Ico (0:ℝ) 1)
    (initial : Initial P (infima F.e (fun j => F.i (v j)) u) γ) : False := by
  let : MeasurableSpace F.L := borel F.L
  let : BorelSpace F.L := ⟨rfl⟩
  let : MeasurableSpace F.G := borel F.G
  let : BorelSpace F.G := ⟨rfl⟩
  have : LocallyCompactSpace F.G := F.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology F.G := F.e.exp.symm.secondCountableTopology
  let ν : Measure F.G := haar
  have hν := haar_log F.e F.D ν F.H.smooth
  have := haar_right F.e F.D ν F.H.smooth
  have := haar_inv F.e F.D ν F.H.smooth
  obtain ⟨δ,m⟩ := margin_exists hγ
  apply initial.impossible m
  intro q d k W
  obtain ⟨B⟩ := integral_list (ι := ι) (κ := κ) (Λ := Λ) m k
  have l := weighted_letters F.substitution v (scale δ q) (fun j => (W.len j).1)
  exact W.improvement F v hν FR B sys raw l ex

end QINilpotent.PaperI.Upper
