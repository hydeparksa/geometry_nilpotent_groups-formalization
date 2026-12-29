module

public import QINilpotent.PaperI.AuditCompatibility.Representatives
public import QINilpotent.PaperI.ChoiceLift.Stationary
public import QINilpotent.PaperI.Simultaneous.Theorem

/-! Paper I §21, pr:simultaneous. The specified cochain, every attained quotient and both ordinary markings have the very same lift. -/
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
    (O : Ordinary d V W) {Z : Change e T.shift.koopman d}
    (eq : ∀ a, (fun ω => T.jet ω a) =ᵐ[μ] rep (Z.θ a))
    (hP : ScalarCuts e T.shift.koopman P)
    (Λ : Dual ℝ (ℕ → ℝ)) (correct : Extends Λ)
include D C u v FR eq hP correct

set_option maxHeartbeats 800000 in
theorem specified_simultaneous (s : L →ₗ[ℝ] Chains L)
    (hs : ∀ z, boundary e (s (boundary e z)) = boundary e z)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (I : LieIdeal ℝ M) (Y : Piece I (Mark.second I) U),
      (∀ J : LieIdeal ℝ M, T.WeakAttained J.toSubmodule → I ≤ J) →
      Cocycle.Realising I.toSubmodule Z →
    ∃ (mc : MC e T.shift.koopman Z.ψ) (hn : Attains I Z.ψ) (B : L ≃ₗ⁅ℝ⁆ M),
      B.toLinearEquiv.toLinearMap =
        (Choices.full T.shift.stationary C.smooth mc hn Y s).value hP.space Λ ∧
      (∀ J : LieIdeal ℝ M, T.WeakAttained J.toSubmodule →
        ∃ hj : Attains J Z.ψ,
          (third J).mkQ.toLinearMap.comp B.toLinearEquiv.toLinearMap =
            (Choices.intrinsic T.shift.stationary C.smooth mc hj (Piece.standard (second_le J))
              (Piece.standard (third_le J))).value hP.space Λ) ∧
      (∀ a, O.p (B a) = T.firstMark O.p a) ∧
      ∀ z, T.Primitive P O.p z →
        ∀ a (f : Dual ℝ W), f (O.q (B a)) =
          Λ (fun j => f (T.secondSeq O.p O.q O.γ z j a)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _ _ _ _ I Y low hz
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨h,mom⟩ := T.stationary_of_jet D C u v eq
  obtain ⟨K,qi⟩ := T.words v u
  have hc := hP.common T.shift.stationary C.smooth
  have least := (T.weak_least_iff D C u v I).mpr ⟨(T.weak_attained_iff D C u v).mpr
    ⟨h.acts,rep Z.b,Z.ψ,hz.gauge h,hz.twisted D h,hz.attained⟩,low⟩
  let mc := (hz.changed D h Q).mc D C
  let hn := (Cocycle.concentrated_iff D I).mp hz.attained
  obtain ⟨B,hb,q⟩ := h.specified_lift Q C mom (T.regular v D Q)
    (u.compact 1) (unit_nhds G) (v.compact 1) (unit_nhds H) qi
    (T.on_compacts v) T.log_zero FR hc Λ correct s hs I Y (Piece.standard (third_le I)) least hz
  refine ⟨mc,hn,B,hb,fun J hj => ?_,fun a => ?_,fun z hz' a f => ?_⟩
  · obtain ⟨k,t⟩ := q.project h.stationary C.smooth mc hn _ _ hc (low _ hj)
      (Piece.standard (second_le J)) (Piece.standard (third_le J)) Λ
    exact ⟨k,(intrinsic_iff h.stationary C.smooth mc k _ _ hc Λ _).mp t⟩
  · have he := kill_second O.p O.kill I _ (q a).1
    rw [map_sub,sub_eq_zero] at he
    exact he.trans ((Z.unchanged O h.stationary a).trans (T.firstMark_eq eq O.p a).symm)
  · have k := q.enlarge h.stationary C.smooth mc hn _ _ hc (le_refl I)
      (Piece.standard (second_le I)) (Piece.standard (third_le I)) Λ hn
    simp_rw [T.secondSeq_eq eq O]
    exact (Z.ordinary_of_intrinsic O h.stationary D C hc (hz.centre O.p O.kill)
      ((T.primitive_iff eq O hP z).mp hz') Λ correct I mc hn k).2 a f

end QINilpotent.PaperI.Hull.RegularHull
