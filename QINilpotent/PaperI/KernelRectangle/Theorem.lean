module

public import QINilpotent.PaperI.KernelRectangle.Row
public import QINilpotent.PaperI.LoopStrict.Theorem

/-! Paper I §15, eq:finalinner. The rowwise and simultaneous bounds are
infimum estimates. The statement makes no endpoint assertion about a
particular power on these groups. -/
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


structure FinalInner (T : Triple U ℝ) (D J : Subgroup G)
    (g : Dual ℝ U → G → ENNReal → ℝ) : Prop where
  row : ∀ l ∈ T.first.dualAnnihilator,
    let t := threshold (PowerOn D (g l))
    let s := threshold (PowerOn J (g l))
    s ≤ t/(1+2*t)
  whole : regularCost T D g ≤ 1 / 3
  passive : regularCost T J g ≤ 1 / 5

theorem final_inner :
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
    Diagonal T κ → FinalInner T (b.D C) J g := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill f T N NS b g J powers commute A
  have E := strict_commuting Q C h mom hc I V hn p kill f powers commute
  refine ⟨final_row Q C h mom hc I V hn p kill f powers commute A,?_,?_⟩
  · exact E.t_le.trans (by norm_num)
  exact E.s_le.trans (by norm_num)

end Kernels

end QINilpotent.PaperI
