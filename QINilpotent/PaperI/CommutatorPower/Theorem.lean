module

public import QINilpotent.PaperI.CommutatorPower.First

/-! Both assertions of the conjugation lemma for a marked stationary cocycle. -/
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
variable (Q : Split D) (h : F.Marked e S θ)
variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (mom : ∀ a, PolyMoments μ (rep (θ a)))

include mom in
omit [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ U] in
theorem eta_moments (p : M →ₗ[ℝ] U) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ a l, PolyMoments μ (eta p θ a l) := by
  intro _ _ a l
  exact (PolyMoments.rows _).mp (mom a).fluctuation (l.comp p)

include h mom C in
theorem Marked.le_conj :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ),
      let b := h.firstMap D C I hn
      let w := fun f => errorSize V f e S θ
      ModGain (b.D C) w (fixedLayer (avg θ) V) ∧
        ModPower (b.DOver V C (LinearMap.ker ((Q.project 0).comp V.s))) w
          (actionRange (avg θ) V) (1/2) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn b w
  obtain ⟨P,hP⟩ := h.cuts C
  have mc := h.mc D C
  obtain ⟨R⟩ := Mark.transport C D h.stationary I V mc hn
  have hm := eta_moments D mom V.p
  exact ⟨le_conj_first h.stationary C.smooth mc hn V hP R h.strong C b h.acts.spatial hm,
    le_conj_second h.stationary C.smooth mc hn V hP R h.strong C b h.acts.spatial hm
      (Q.project 0) Q.ordinary.kill (fun x => (h.first_kernel D C Q x).mp)⟩

end Cocycle

end QINilpotent.PaperI.Scaling
