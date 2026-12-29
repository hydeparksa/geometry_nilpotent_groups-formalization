module

public import QINilpotent.PaperI.AreaRows.Integral
public import QINilpotent.PaperI.CommutatorPower.Theorem
public import QINilpotent.PaperI.InnerScaling.Attained

/-! Every scalar row of the entire inner additive error satisfies the physical hypotheses for the area estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

open PaperII PaperII.Weak
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} (D : CentralFiltration d m) {c : ℕ} (C : CentralFiltration e c)
    (h : F.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

include h mom C in
theorem actual_row :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ) (l : Dual ℝ U),
      let b := h.firstMap D C I hn
      PhysicalRow e S (b.D C) (FirstMap.inner (avg θ) I)
        (Scalar.integral e S ((eta V.p θ).flip l)) ((eta V.p θ).flip l) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn l b
  obtain ⟨B,hB⟩ := h.cuts C
  have mc := h.mc D C
  obtain ⟨R⟩ := Mark.transport C D h.stationary I V mc hn
  refine PhysicalRow.of_integral h.strong (b.exp_mem C)
    (Scaling.inner_additive h.stationary C.smooth mc hn V hB R h.strong C b l)
    (fun X _ => Cocycle.eta_moments D mom V.p X l) ?_
  intro X hX
  refine inner_centred hn h.stationary mc hB C b ⟨X,hX⟩ (l.comp V.p) ?_
  intro y hy
  rw [LinearMap.comp_apply,V.kill _ hy,map_zero]

end QINilpotent.PaperI.Areas
