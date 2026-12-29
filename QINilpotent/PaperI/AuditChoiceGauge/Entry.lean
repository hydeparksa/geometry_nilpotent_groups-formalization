module

public import QINilpotent.PaperI.AuditChoiceGauge.Intrinsic

/-! Paper I §§2, 21. Every admissible gauge supplies the intrinsic entries of all ideals it attains, even without centring. -/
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
    (T : RegularHull μ e d)
variable [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    {m : ℕ} (D : CentralFiltration d m)
    [FiniteDimensional ℝ L] [IsIsometricSMul G G] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (u : Subdivision G) (v : Subdivision H)
    {b : Ω → M} {w : L → Ω → M} {N : Submodule ℝ M}

include D C u v

theorem intrinsic_entry (hw : WeakLog T.shift.koopman e b w) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    ∀ I : LieIdeal ℝ M, T.RealisedBy I.toSubmodule b w →
      ∃! k, Intrinsic T.shift.stationary C.smooth I (T.changedJet b w) k := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ _ I real
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨θ,eq,h,_⟩ := T.marked v D C u
  obtain ⟨Z,rfl,k,g,_⟩ := h.changing D C Q (hw.gauge C.smooth h.strong h.acts.spatial)
  have mc := (h.change D Q (hw.poly.all.congr (k.unique (rep_real _))) (fun a => (g a).all)).mc D C
  have hn := (Cocycle.concentrated_iff D I).mp ((T.realised_iff C hw k eq).mp real)
  let a := intrinsic T.shift.stationary C.smooth mc hn
    (Piece.standard (second_le I)) (Piece.standard (third_le I))
  have p : Intrinsic T.shift.stationary C.smooth I (T.changedJet b w) a :=
    ⟨Z.ψ,T.changed_jet_eq C hw k eq,mc,hn,rfl⟩
  exact ⟨a,p,fun _ q => q.unique p⟩

end QINilpotent.PaperI.Hull.RegularHull
