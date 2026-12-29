module

public import QINilpotent.PaperI.CentredGauge.Actual

/-! The marked conclusion with the choice of a least and centred gauge discharged. -/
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
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable (h : F.Marked e S θ)
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (O : Ordinary d V W) {P : ℕ → Space S} (hP : Common e P)
    (hp : Function.Surjective O.p)
    (ker : ∀ y, O.p y = 0 → y ∈ series D 1)

include h hP hp ker

theorem Marked.of_attained_small :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ I : LieIdeal ℝ M, F.Attained e S I.toSubmodule → third I = ⊥ → Rigidity C O P θ := by
  intro _ _ I ha ht
  obtain ⟨Z,hθ,hZ⟩ := h.realising D C (fun _ _ hy => I.lie_mem hy) ha
  subst θ
  exact h.of_third_zero D C O hP hp ker hZ.log.all (fun a => (hZ.deriv a).all)
    (hZ.centre _ O.kill) I ((concentrated_iff D I).mp hZ.attained) ht

theorem Marked.of_least_detection :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    (∀ (I : LieIdeal ℝ M) (Z : Change e S d),
      F.Least e S I.toSubmodule → Z.θ = θ → Realising I.toSubmodule Z →
      Central I ∧ Detection (h.acts.spatial.fourthAction h.strong) e Z.ψ
        (Piece.standard (second_le I))) →
    Rigidity C O P θ := by
  intro _ _ _ detect
  obtain ⟨I,Z,hI,hθ,hZ⟩ := h.least_realising D C
  obtain ⟨hc,hd⟩ := detect I Z hI hθ hZ
  subst θ
  exact h.of_detection D C O hP hp ker hZ.log.all (fun a => (hZ.deriv a).all)
    (hZ.centre _ O.kill) I ((concentrated_iff D I).mp hZ.attained) hc hd

end Cocycle

end QINilpotent.PaperI.Scaling
