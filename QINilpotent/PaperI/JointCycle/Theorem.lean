module

public import QINilpotent.PaperI.JointCycle.Detection
public import QINilpotent.PaperI.CentredGauge.Endpoint
public import QINilpotent.PaperI.CommutatorPower.Gauge

/-! Paper I §17. Apply the cycle correction on the least centred gauge. The separating scalar windows and centrality suffice for every common choice of cuts and linear extension. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open OneThird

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

variable (mom : ∀ a, PolyMoments μ (rep (θ a)))

include h hP hp ker mom

theorem Marked.of_windows :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    (∀ (I : LieIdeal ℝ M) (Z : Change e S d),
      F.Least e S I.toSubmodule → Z.θ = θ → Realising I.toSubmodule Z →
      Central I ∧ MaximalWindows e S Z.ψ (Piece.standard (second_le I))
        (Piece.standard (Detection.fourth_le I))) →
    Rigidity C O P θ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ _ exactWindows
  apply h.of_least_detection D C O hP hp ker
  intro I Z least eq hz
  obtain ⟨central,win⟩ := exactWindows I Z least eq hz
  subst θ
  obtain ⟨Q⟩ := split_exists D
  have act := hz.changed D h Q
  have hn := (concentrated_iff D I).mp hz.attained
  have poly := h.after_moments D C mom (hz.gauge h) (hz.twisted D h)
  have scalar := eta_moments D poly (Piece.standard (second_le I)).p
  exact ⟨central,detection h.acts.spatial h.strong h.stationary C (act.mc D C)
    hn (fun a l => (scalar a l).all) _ central win⟩

end Cocycle

end QINilpotent.PaperI.Scaling
