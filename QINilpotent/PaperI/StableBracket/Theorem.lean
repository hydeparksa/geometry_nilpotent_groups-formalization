module

public import QINilpotent.PaperI.StableBracket.Result

/-! The stable bracket corollary for every attained ideal and every choice of sections. -/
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
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W]
    (h : F.Marked e S θ) (mom : ∀ a, PolyMoments μ (rep (θ a)))

include h mom C

theorem Marked.co_beta (Q : Split D) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (T : Piece (second I) (third I) W)
      (hn : Attains I θ),
      StableBracket (Scaling.residual S θ V C (h.firstMap D C I hn)) (beta V T)
        (LinearMap.ker ((Q.project 0).comp V.s)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V T hn
  let b := h.firstMap D C I hn
  obtain ⟨fixed,hidden⟩ := h.le_conj D C Q mom I V hn
  refine stable_bracket (avg θ) V T (residual_mono V C b)
    (h.le_transport D C mom I V T hn) ?_ ?_
  · rw [residual_top]
    exact fixed.le
  · exact ModGain.le ⟨1/2,by norm_num,by norm_num,hidden⟩

end Cocycle

end QINilpotent.PaperI.Scaling
