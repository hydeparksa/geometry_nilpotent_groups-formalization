module

public import QINilpotent.PaperI.KernelJoint.Source
public import QINilpotent.PaperI.KernelPhysical.Theorem
public import QINilpotent.PaperI.KernelRank.Measure

/-! Paper I §15, th:common. A maximal-rank scalar reading detects the
joint first kernel. Its full inverse images commute with the second
intrinsic terms on both sides. -/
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

    [FiniteDimensional ℝ Z]

include Q C h mom

theorem th_common :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (P : Piece (third I) (fourth I) Z), Central I →
    let T := tensor V P.p
    let b := h.firstMap D C I hn
    let f := fun l => Scalar.integral e S ((eta V.p θ).flip l)
    (∀ q ≠ 0, Inputs (slice T q) e S (FirstMap.inner (avg θ) I)
      (V.p.comp (avg θ)) (b.D C) (b.DOver V C (slice T q).first) f) →
    ∀ q, Maximal T q →
      (slice T q).first = T.first ∧
      (∀ x ∈ I, V.p x ∈ T.first ↔ ∀ z ∈ Mark.second I, ⁅x,z⁆ = 0) ∧
      (∀ X ∈ FirstMap.over (avg θ) V T.first,
        ∀ Y ∈ derived e (FirstMap.inner (avg θ) I), e.ad X Y = 0) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn P hc T b f supplied q hq
  have flat := central_fourth hc
  exact ⟨kernel_equal Q C h mom I V hn P.p P.kill supplied q hq,
    fun _ hx => joint_iff V P flat hx,source_commutes D C h I V hn P flat⟩

end Kernels

end QINilpotent.PaperI
