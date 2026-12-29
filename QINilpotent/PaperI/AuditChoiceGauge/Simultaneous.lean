module

public import QINilpotent.PaperI.AuditChoiceGauge.Entry
public import QINilpotent.PaperI.AuditCompatibility.Lift

/-! Paper I, intro:choices. One lift for all attained ideals after fixing the actual weak logarithm. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.RegularHull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Choices Scaling
universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G H M : Type*} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (T : RegularHull μ e d)
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}
variable [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    {m : ℕ} (D : CentralFiltration d m)
    [FiniteDimensional ℝ L] [IsIsometricSMul G G] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (u : Subdivision G) (v : Subdivision H)
universe w
variable (FR : Estimates.Heat.Input.{0,w})
    {b : Ω → M} {w : L → Ω → M}
include D C u v FR

set_option maxHeartbeats 800000 in
theorem weak_simultaneous (O : Ordinary d V W) (hP : ScalarCuts e T.shift.koopman P)
    (Λ : Dual ℝ (ℕ → ℝ)) (correct : Extends Λ) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    ∀ I : LieIdeal ℝ M, (∀ J : LieIdeal ℝ M, T.WeakAttained J.toSubmodule → I ≤ J) →
      T.CentredGauge I b w →
      ∃ B : L ≃ₗ[ℝ] M,
        (∀ x y, B (e.ad x y) = d.ad (B x) (B y)) ∧
        (∀ a, O.p (B a) = T.firstMark O.p a) ∧
        (∀ z, T.Primitive P O.p z →
          ∀ a (f : Dual ℝ W), f (O.q (B a)) =
            Λ (fun j => f (T.secondSeq O.p O.q O.γ z j a))) ∧
        ∀ J : LieIdeal ℝ M, T.WeakAttained J.toSubmodule →
          ∃ k, Intrinsic T.shift.stationary C.smooth J (T.changedJet b w) k ∧
            (third J).mkQ.toLinearMap.comp B.toLinearMap = k.value hP.space Λ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ _ I low gauge
  obtain ⟨Z,eq,_,_,jet,hz⟩ :=
    T.weak_representative D C u v (N := I.toSubmodule) gauge.1 gauge.2.1 gauge.2.2
  obtain ⟨s,hs⟩ := split_boundary (boundary e)
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  obtain ⟨mc,_,B,_,all,a,t⟩ := T.specified_simultaneous D C u v FR O eq hP Λ correct s hs I
    (Piece.standard (second_le I)) low hz
  refine ⟨B.toLinearEquiv,B.map_lie,a,t,fun J hJ => ?_⟩
  obtain ⟨hj,k⟩ := all J hJ
  exact ⟨_,⟨Z.ψ,jet,mc,hj,rfl⟩,k⟩

end QINilpotent.PaperI.Hull.RegularHull
