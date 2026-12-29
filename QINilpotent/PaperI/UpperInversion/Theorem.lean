module

public import QINilpotent.PaperI.UpperInversion.Equation

/-! The time-letter theorem with random drift on the §14 list. Anchoring is used only to establish initial growth. -/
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

variable {ι κ Λ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι]
    {c : ℕ} (F : Geometry.Free.Model V c) (v : Basis (Axis ι κ Λ) ℝ V)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {δ q : ℝ} (B : IntegralList ι κ Λ δ q)
local notation "∂₀" => letter F.H v
variable {β : ι → Hilbert μ} (hp : ∀ i, PolyMoments μ (β i))
    {u z : Family F.e μ} (h : ∀ i, Moments (Heat.Drift.commutator (shear v) F u i))
universe w
variable [Fintype κ] [Fintype Λ]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))
    (FR : Heat.Input.{0,w}) [IsProbabilityMeasure μ]
    {σ : DyadicLaw F.G} (b : Letters σ F.e (fun j => F.i (v j)) (scale δ q))
include hν FR b B

set_option maxHeartbeats 600000 in
theorem IntegralList.invert {d r : ℝ} {f : F.G → Hilbert μ} (hc : Continuous f)
    (bound : BoxCost d (sample σ (anchored f)))
    (eq : u = atHeight r (paired ν (sample σ f) (sample_cont σ hc)))
    (heat : High (Square μ) (ν.map F.e.exp.symm) ((∂₀ .clock u - combine hp h) +
      ∑ j : ι, ∂₀ (.space (some j)) (∂₀ (.space (some j)) u)))
    (other : ∀ j, (∀ l, j ≠ .space (some l)) → j ≠ .clock →
      High (Square μ) (ν.map F.e.exp.symm) ((∂₀ j ^ 2) u)) :
    High (Square μ) (ν.map F.e.exp.symm) u := by
  let y := atHeight r (paired (e := F.e) ν (sample σ (anchored f)) (sample_cont σ (anchored_cont hc)))
  have he (j) : ∂₀ j y = ∂₀ j u := by
    rw [eq]
    exact anchored_derivative ν σ _ hc _ _
  have hy : High (Square μ) (ν.map F.e.exp.symm) y := by
    refine Heat.Drift.time_on_list F (ν.map F.e.exp.symm) ν B.T B.pos B.lengths
      (anchored_cont hc) bound rfl (shear v) b (FR F v _) B.clock
      (B.weight v) hp (B.equation F v hp h he) heat ?_
    intro j hj ne
    refine ⟨2,by decide,?_⟩
    change High _ _ ((∂₀ j ^ 2) y)
    rw [pow_two,mul_apply_eq_comp,he,← mul_apply_eq_comp,← pow_two]
    exact other j (B.remaining hj) ne
  apply High.of_powers F.H (squareCosts μ) v
  intro j
  refine ⟨1,?_⟩
  rw [pow_one]
  change High _ _ (∂₀ j u)
  rw [← he]
  exact hy.derivative (squareCosts μ) F.H _

end QINilpotent.PaperI.Upper
