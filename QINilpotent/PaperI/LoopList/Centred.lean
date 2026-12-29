module

public import QINilpotent.PaperI.LoopMark.Theorem
public import QINilpotent.PaperI.AreaRows.Actual
public import QINilpotent.PaperI.ScaleSmall.Flows

/-! The inner error has zero linear drift already on any single inner one-parameter subgroup. The list therefore need not span the inner group. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

open scoped RealInnerProductSpace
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

include C h in
theorem line_centred :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (X : L) (_hx : X ∈ FirstMap.inner (avg θ) I)
      (l : Dual ℝ U) (y : Hilbert μ),
      (∀ t : ℝ, S.T (e.exp (t • X)) y = y) → ⟪y,eta V.p θ X l⟫ = 0 := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn X hx l y hy
  obtain ⟨P,hP⟩ := h.cuts C
  have mc := h.mc D C
  obtain ⟨R⟩ := Mark.transport C D h.stationary I V mc hn
  let b := h.firstMap D C I hn
  let a := ((eta V.p θ).flip l).comp (FirstMap.inner (avg θ) I).subtype
  have hj : e.matches (b.D C) (FirstMap.inner (avg θ) I) := b.exp_mem C
  have red (z) : a z ∈ (Space.fixed (subgroup S (b.D C)) ⊤).Wᗮ := by
    rw [fixed_subgroup]
    exact ((Space.fixed S (b.D C)).W.starProjection_apply_eq_zero_iff.mp
      (mc.conditional h.stationary C.smooth hn V hP C b z.property l))
  exact Scaling.flow (strong_subgroup _ h.strong) red (restrict C hj)
    (inner_additive h.stationary C.smooth mc hn V hP R h.strong C b l) ⟨X,hx⟩ hy

end QINilpotent.PaperI.Loops
