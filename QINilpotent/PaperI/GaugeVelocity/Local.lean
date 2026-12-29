module

public import QINilpotent.PaperI.GaugeVelocity.Law

/-! The local moment bound survives a change by an unbounded gauge. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (r : F.Acts S)
variable {b : Values M (Hilbert μ)} (hb : HasMoments μ (rep b))

theorem Acts.change_bounded (h : F.LocallyBounded) :
    (r.change Q hb).LocallyBounded := by
  intro g p hp ht
  obtain ⟨q,hq,tq,bq⟩ := two_bound μ (change_poly Q) hp ht
  obtain ⟨B,hB⟩ := h g q hq tq
  let R := max B (lpNorm (rep b) q μ)
  let A := ‖ContinuousLinearMap.inl ℝ M M‖ * R + ‖ContinuousLinearMap.inr ℝ M M‖ * R
  obtain ⟨K,hK⟩ := bq (max R A)
  refine ⟨K,?_⟩
  filter_upwards [hB] with k hk
  have bb : lpNorm (rep b) q μ ≤ R := le_max_right _ _
  apply hK (rep b) (fun ω => (F.b k ω,rep b (F.shift k ω))) hb
    ((F.moments k).pair (hb.shift (F.mp k))) (bb.trans (le_max_left _ _))
  apply le_trans _ (le_max_right _ A)
  exact lp_pair (F.moments k) (hb.shift (F.mp k)) hq tq (hk.trans (le_max_left _ _))
    (by rw [lp_shift q hb (F.mp k)]; exact bb)

variable (Z : Change e S d)

theorem Acts.transform (h : F.Velocity e Z.θ) (strong : S.Strong)
    (hb : HasMoments μ (rep Z.b)) (hm : ∀ a, HasMoments μ (rep (Z.d a)))
    (hF : F.LocallyBounded) :
    (r.change Q hb).Acts S ∧ (r.change Q hb).Velocity e Z.ψ ∧ (r.change Q hb).LocallyBounded :=
  ⟨r.change_acts Q hb,h.changed Q r hb strong Z.log_deriv hm Z.gauged,r.change_bounded Q hb hF⟩

end Cocycle

end QINilpotent.PaperI.Scaling
