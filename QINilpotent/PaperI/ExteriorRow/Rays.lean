module

public import QINilpotent.PaperI.ExteriorRow.Compare

/-! The two gains hold on every physical line in the common kernel of the
regular row and its corresponding passive coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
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
    {ι : Type*} [Fintype ι] [DecidableEq ι]

include Q C h mom

theorem row_rays :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let J := b.DOver V C T.first
    ∀ (A : Ordered.Diagonal T ι), Inside T (b.D C) J w →
    ∀ j, ∀ X ∈ FirstMap.over (avg θ) V (both A j),
    let s := sigma A J w j
    (∀ t : ℝ, 2/3 < t → RayPower e (w (A.p j)) X t) ∧
      ∀ t : ℝ, s/(1+s) < t → RayPower e (w (A.x j)) X t := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill T b w J A ins j X hX s
  have B₀ := inner_bounds (D := D) C h mom I V hn
  let k := c + m + 1
  let W := Geometry.Free.model (Bool → ℝ) (show 0 < k by unfold k; omega)
  let v := Ordered.Data.basis Bool
  have lc : c ≤ k := by unfold k; omega
  have lm : m ≤ k := by unfold k; omega
  let N := FirstMap.inner (avg θ) I
  have trial (Y : N) :
      (V.p (avg θ Y.val) = A.e j → ∀ t : ℝ, 2/3 < t → RayPower e (w (A.p j)) X t) ∧
      (V.p (avg θ Y.val) = A.s j → (∀ t : ℝ, 2/3 < t → RayPower e (w (A.p j)) X t) →
        ∀ t : ℝ, s/(1+s) < t → RayPower e (w (A.x j)) X t) := by
    let Z := fun a : Bool => cond a Y.val X
    have hz (a : Bool) : Z a ∈ N := by cases a; exact hX.1; exact Y.property
    obtain ⟨sys⟩ := Loops.free_system Q C h mom W v Z lc lm I V hn p kill hz
    exact compare (f := fun l => Scalar.integral e S ((eta V.p θ).flip l)) A j C
      (b.exp_mem C) (C.exp_mem (b.over_closed V T.first)) B₀.raw ins W v Z lc hz hX.2 sys
  obtain ⟨E,hE⟩ := b.marking_onto V (A.e j)
  obtain ⟨Y,hY⟩ := b.marking_onto V (A.s j)
  have read := (trial E).1 hE
  exact ⟨read,(trial Y).2 hY read⟩

end Exterior

end QINilpotent.PaperI
