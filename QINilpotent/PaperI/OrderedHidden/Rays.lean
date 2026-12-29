module

public import QINilpotent.PaperI.OrderedHidden.Free

/-! Choose arbitrary inner lifts over the given corrected directions.
The original hidden direction is fixed throughout. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry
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

theorem hidden_rays :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ z ∈ fourth I, p z = 0),
    let T := Detection.tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    ∀ (A : Diagonal T ι), radical T = T.first →
    Rates T (b.D C) (b.DOver V C T.first) w →
    ∀ j, ∀ Y ∈ FirstMap.over (avg θ) V T.common,
      RayPower e (w (A.x j)) Y (1/4) ∧ RayPower e (w (A.p j)) Y (1/2) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill T b w A rad rates j Y hY
  have B₀ := inner_bounds (D := D) C h mom I V hn
  obtain ⟨E,hE⟩ := b.marking_onto V (A.e j)
  obtain ⟨P,hP⟩ := b.marking_onto V (A.s j)
  let X : Fin 3 → L := ![Y,E.val,P.val]
  have hx (a : Fin 3) : X a ∈ FirstMap.inner (avg θ) I := by
    have tests : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases tests with rfl|rfl|rfl
    · exact hY.1
    · exact E.property
    exact P.property
  let n := c+m+1
  let W := Geometry.Free.model (Fin 3 → ℝ) (show 0 < n by unfold n; omega)
  let v := Data.basis (Fin 3)
  have hc : c ≤ n := by unfold n; omega
  have hm : m ≤ n := by unfold n; omega
  obtain ⟨sys⟩ := Loops.free_system Q C h mom W v X hc hm I V hn p kill hx
  exact Hidden.from_comparison (f := fun l => Scalar.integral e S ((eta V.p θ).flip l))
    A C (b.exp_mem C) (C.exp_mem (b.over_closed V T.first)) B₀.raw rates rad
    W v X hc hx j hY.2 hP hE sys

end Ordered

end QINilpotent.PaperI
