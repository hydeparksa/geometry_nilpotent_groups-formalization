module

public import QINilpotent.PaperI.UpperInversion.System

/-! An equality of pairings for each test is enough. All terms depend only on derivatives of the potential. -/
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

include B in
theorem IntegralList.equation (he : ∀ j, ∂₀ j z = ∂₀ j u) :
    Heat.Drift.Equation (shear v) F B.T (fun ω i => β i ω) z ((∂₀ .clock u - combine hp h) +
      ∑ j : ι, ∂₀ (.space (some j)) (∂₀ (.space (some j)) u)) := by
  have hc (j) : Heat.Drift.commutator (shear v) F z j =
      Heat.Drift.commutator (shear v) F u j := by
    change ∂₀ (.space (some j)) (∂₀ (.space none) z) - ∂₀ (.space none) (∂₀ (.space (some j)) z)
      = ∂₀ (.space (some j)) (∂₀ (.space none) u) - ∂₀ (.space none) (∂₀ (.space (some j)) u)
    rw [he,he]
  have ht : Estimates.D F.H.central.smooth (F.i ((shear v).b (shear v).y)) z = ∂₀ .clock u :=
    he .clock
  intro n φ
  rw [← B.squares F v u,ht,B.squares F v z]
  simp_rw [hc,he]
  rw [← B.squares F v u]
  simp only [Pi.add_apply,Pi.sub_apply,LinearMap.add_apply,LinearMap.sub_apply]
  refine (Lp.coeFn_add _ _).trans ?_
  have eq := (Lp.coeFn_sub (∂₀ .clock u n φ) (combine hp h n φ)).trans
    ((EventuallyEq.rfl).sub (combine_ae hp h n φ))
  exact eq.add EventuallyEq.rfl

end QINilpotent.PaperI.Upper
