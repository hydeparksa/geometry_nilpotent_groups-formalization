module

public import QINilpotent.PaperI.AuditChoiceGauge.Simultaneous
public import QINilpotent.PaperI.AuditCompatibility.Ambiguity

/-! Paper I, intro:choices. The ambiguity theorem for the gauge and the prescribed weak derivatives, without assumptions on representatives. -/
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
omit [FiniteDimensional ℝ W] in
theorem weak_ambiguity {R : ℕ → Hilbert μ →L[ℝ] Hilbert μ}
    (q : M →ₗ[ℝ] W) (ker : q.ker ⊓ series D 1 ≤ series D 2)
    (B B' : L ≃ₗ[ℝ] M)
    (lie : ∀ x y, B (e.ad x y) = d.ad (B x) (B y))
    (lie' : ∀ x y, B' (e.ad x y) = d.ad (B' x) (B' y)) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    ∀ I : LieIdeal ℝ M, (∀ J : LieIdeal ℝ M, T.WeakAttained J.toSubmodule → I ≤ J) →
      T.CentredGauge I b w →
      ∀ k, Intrinsic T.shift.stationary C.smooth I (T.changedJet b w) k →
      k.PartialValue P ((third I).mkQ.toLinearMap.comp B.toLinearMap) →
      k.PartialValue R ((third I).mkQ.toLinearMap.comp B'.toLinearMap) →
      ∃! A : LieDerivation ℝ M M, (∀ y, B' (B.symm y) = y + A y) ∧
        (∀ y, A y ∈ second I) ∧ (∀ y ∈ second I, A y = 0) ∧
        ((∀ x, q (B x) = q (B' x)) → ∀ y, A y ∈ second I ⊓ layer M 2) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ _ I low gauge k hk p r
  obtain ⟨Z,eq,_,_,jet,hz⟩ :=
    T.weak_representative D C u v (N := I.toSubmodule) gauge.1 gauge.2.1 gauge.2.2
  obtain ⟨ψ,hψ,m,n,rfl⟩ := hk
  have he := (T.canonical_field D C u v gauge.1).unique hψ jet
  subst ψ
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  let f : L ≃ₗ⁅ℝ⁆ M := { B with map_lie' := lie _ _ }
  let f' : L ≃ₗ⁅ℝ⁆ M := { B' with map_lie' := lie' _ _ }
  obtain ⟨A,⟨t,a⟩,s⟩ := T.ambiguity (P := P) (R := R) D C u v FR eq q ker I
    (Piece.standard (second_le I)) (Piece.standard (third_le I)) low hz m n f f' p r
  refine ⟨A,⟨t.formula,t.image,t.kills,a⟩,?_⟩
  rintro A' ⟨t',a',k',s'⟩
  exact s A' ⟨⟨t',a',k'⟩,s'⟩

end QINilpotent.PaperI.Hull.RegularHull
