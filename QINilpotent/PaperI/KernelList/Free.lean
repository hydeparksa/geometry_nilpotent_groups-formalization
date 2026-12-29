module

public import QINilpotent.PaperI.KernelList.Build

/-! Lift the common second marking on all generators, including repeated
physical directions, and take one scalar system per functional. -/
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
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    {k : ℕ} (W : Geometry.Free.Model P k) (v : Basis ι ℝ P) (X : ι → L) (lc : c ≤ k) (lm : m ≤ k)

include Q C h mom lm lc

theorem free_shared :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (_hn : Attains I θ)
      (p : M →ₗ[ℝ] Z) (_kill : ∀ a ∈ fourth I, p a = 0)
      (_hx : ∀ j, X j ∈ FirstMap.inner (avg θ) I),
    let r := W.hom C lc (v.constr ℝ X)
    Nonempty (Shared (action S r) W.e (fun j => W.i (v j))
      (fun j => V.p (avg θ (X j))) (tensor V p)
      (fun l g => Scalar.integral e S ((eta V.p θ).flip l) (r g))) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill hx
  obtain ⟨M₀⟩ := second_mark D C h I V hn
  exact build Q C h mom W.H v (W.letter C lc v X)
    (W.cont _ _ _) (W.cont D lm (v.constr ℝ (fun j => M₀.ref (X j))))
    I V hn M₀ p kill hx (W.letter D lm v (fun j => M₀.ref (X j)))

end Kernels

end QINilpotent.PaperI
