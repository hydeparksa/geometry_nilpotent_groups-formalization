module

public import QINilpotent.PaperI.KernelRectangle.Bound
public import QINilpotent.PaperI.KernelRectangle.Diagonal
public import QINilpotent.PaperI.KernelJoint.Theorem

/-! Paper I §15, eq:finalinner for one regular row. Both lifts use the
same inner marking. The commutator is a single derived direction. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry Ordered Loops
open scoped Classical
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {B : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : B.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hc : OnCompacts μ B.b)

include Q C h mom hc


theorem final_row :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
    let T := tensor V p
    let N := FirstMap.inner (avg θ) I
    let NS := FirstMap.over (avg θ) V T.first
    let b := h.firstMap D C I hn
    let g := fun l => errorSize V l e S θ
    let J := b.DOver V C T.first
    GroupPowers e N (V.p.comp (avg θ)) f g (b.D C) J →
    (∀ X ∈ NS, ∀ Y ∈ derived e N, e.ad X Y = 0) →
    ∀ (_A : Diagonal T κ) (l : Dual ℝ U), l ∈ T.first.dualAnnihilator →
    let t := threshold (PowerOn (b.D C) (g l))
    let s := threshold (PowerOn J (g l))
    s ≤ t/(1+2*t) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill f T N NS b g J powers commute A l hl t s
  obtain ⟨x,hx⟩ := diagonal_row A hl
  obtain ⟨X,hX⟩ := b.marking_onto V x
  obtain ⟨Y,hY⟩ := b.marking_onto V A.d
  change V.p (avg θ X.val) = x at hX
  change V.p (avg θ Y.val) = A.d at hY
  have act : Y.val ∈ NS := by
    refine ⟨Y.property,?_⟩
    change V.p (avg θ Y.val) ∈ T.first
    rw [hY]
    exact A.passive
  have E := loop_commuting Q C h mom hc I V hn p kill f powers X X.property Y act
    (fun z hz => commute z hz _ (Submodule.subset_span ⟨_,X.property,_,Y.property,rfl⟩))
  dsimp only at E
  rw [hX,hY,hx] at E
  exact E

end Kernels

end QINilpotent.PaperI
