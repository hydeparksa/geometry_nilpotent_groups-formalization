module

public import QINilpotent.PaperI.AuditCompatibility.Lift
public import QINilpotent.PaperI.Ambiguity.Ordinary

/-! Paper I §21, th:ambiguity, for two intrinsic readings on arbitrary scalar domains. -/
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
    {Z : Change e T.shift.koopman d}
    (eq : ∀ a, (fun ω => T.jet ω a) =ᵐ[μ] rep (Z.θ a))
    {R : ℕ → Hilbert μ →L[ℝ] Hilbert μ}
include D C u v FR eq

open Ambiguity

set_option maxHeartbeats 800000 in
omit [FiniteDimensional ℝ W] in
theorem ambiguity (q : M →ₗ[ℝ] W)
    (ker : q.ker ⊓ series D 1 ≤ series D 2)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {J : Type*} [AddCommGroup J] [Module ℝ J] [FiniteDimensional ℝ J] :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (I : LieIdeal ℝ M) (X : Piece I (Mark.second I) Y)
      (Y' : Piece (Mark.second I) (third I) J),
      (∀ J : LieIdeal ℝ M, T.WeakAttained J.toSubmodule → I ≤ J) →
      Cocycle.Realising I.toSubmodule Z →
      ∀ (mc : MC e T.shift.koopman Z.ψ) (hn : Attains I Z.ψ) (B B' : L ≃ₗ⁅ℝ⁆ M),
      let a := Choices.intrinsic T.shift.stationary C.smooth mc hn X Y'
      a.PartialValue P ((third I).mkQ.toLinearMap.comp B.toLinearEquiv.toLinearMap) →
      a.PartialValue R ((third I).mkQ.toLinearMap.comp B'.toLinearEquiv.toLinearMap) →
      ∃! A : LieDerivation ℝ M M, Shear I B B' A ∧
        ((∀ x, q (B x) = q (B' x)) → ∀ y, A y ∈ Mark.second I ⊓ layer M 2) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _ _ _ _ I X Y' low hz mc hn B B' a p r
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨h,mom⟩ := T.stationary_of_jet D C u v eq
  obtain ⟨K,qi⟩ := T.words v u
  have least := (T.weak_least_iff D C u v I).mpr ⟨(T.weak_attained_iff D C u v).mpr
    ⟨h.acts,rep Z.b,Z.ψ,hz.gauge h,hz.twisted D h,hz.attained⟩,low⟩
  have hP : ScalarCuts e T.shift.koopman P := p.choose
  have hR : ScalarCuts e T.shift.koopman R := r.choose
  obtain ⟨Λ,l,f⟩ := (a.partial_iff hP).mp p
  obtain ⟨Λ',l',f'⟩ := (a.partial_iff hR).mp r
  have hp := hP.common T.shift.stationary C.smooth
  have hr := hR.common T.shift.stationary C.smooth
  obtain ⟨A,s,unique⟩ := th_ambiguity Q C h mom (T.regular v D Q)
    (u.compact 1) (unit_nhds G) (v.compact 1) (unit_nhds H) qi
    (T.on_compacts v) T.log_zero FR hp hr Λ Λ' l l' I X Y' least hz B B'
    ((intrinsic_iff h.stationary C.smooth mc hn X Y' hp Λ _).mpr f.symm)
    ((intrinsic_iff h.stationary C.smooth mc hn X Y' hr Λ' _).mpr f'.symm)
  refine ⟨A,⟨s,fun same y => ⟨s.image y,?_⟩⟩,fun A' t => unique _ t.1⟩
  change A y ∈ series D 2
  apply ker
  constructor
  · have he := same (B.symm y)
    rw [B.apply_symm_apply,s.formula,map_add] at he
    exact (add_left_cancel ((add_zero _).trans he)).symm
  change A y ∈ series D 1
  rw [Q.mem_iff]
  intro i hi
  rw [show i = 0 by omega,← Q.project_zero]
  exact kill_second (Q.project 0) Q.ordinary.kill I _ (s.image y)

end QINilpotent.PaperI.Hull.RegularHull
