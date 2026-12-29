module

public import QINilpotent.PaperI.KernelJoint.Source
public import QINilpotent.PaperI.LoopWord.Commuting

/-! Paper I §15, le:rectangle. The reader of a derived direction agrees
with the second pairing. The loop bound with relative exponent two
therefore applies to the actual physical infimum. -/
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


theorem rectangle :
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
    radical T = T.first →
    ∀ (A : SecondMark e I (avg θ)) (Y : L), Y ∈ derived e N →
    let l := psi V p (A.ref Y)
    let s := threshold (PowerOn J (g l))
    let w := threshold (RayPower e (g l) Y)
    s ≤ (2 - 2*s)*w := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill f T N NS b g J powers commute rad A Y hY l s w
  have E := loop_bound Q C h mom hc I V hn A p kill f powers 2
    ⟨by norm_num,le_rfl⟩ Y hY
  have same : reader V p (A.ref Y) = l := by
    apply LinearMap.ext
    intro x
    rw [reader_apply,V.kill _ (A.derived hY),map_zero,sub_zero]
    rfl
  dsimp only at E
  rw [same] at E
  refine E ?_ ?_
  · change l ∈ (radical T).dualAnnihilator
    rw [rad]
    exact (Submodule.mem_dualAnnihilator _).mpr fun _ hx =>
      psi_kill V p kill (A.derived hY) hx
  intro X hX b' _
  rw [drop_two]
  exact relative_commute (commute X hX Y hY)

end Kernels

end QINilpotent.PaperI
