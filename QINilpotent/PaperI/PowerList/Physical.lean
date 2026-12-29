module

public import QINilpotent.PaperI.PowerList.High

/-! On a free group the first comparison equations need no choice of the higher markings. Here one may take the mean velocity itself. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable {F : Cocycle μ G d}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) (h : F.Marked e S θ)

variable {P ι U : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {k : ℕ} (W : Free.Model P k) (v : Basis ι ℝ P) (X : ι → L) (lc : c ≤ k) (lm : m ≤ k)

include Q C h mom lm lc in
theorem free_system :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ z ∈ fourth I, p z = 0)
      (_hx : ∀ j, X j ∈ FirstMap.inner (avg θ) I)
      (_span : FirstMap.inner (avg θ) I ≤ Submodule.span ℝ (range X)),
    let r := W.hom C lc (v.constr ℝ X)
    Nonempty (System (action S r) W.e (fun j => W.i (v j))
      (fun j => V.p (avg θ (X j))) (tensor V p)
      (fun l g => Scalar.integral e S ((eta V.p θ).flip l) (r g))) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill hx span
  exact system Q C h W.H v (W.letter C lc v X)
    (W.letter D lm v (fun j => avg θ (X j))) mom (W.cont _ _ _) (W.cont _ _ _)
      I V hn p kill hx span hx (fun _ => rfl)

omit [Fintype ι] in
theorem power_on_letter {b : ℝ} {w : G → ℝ≥0∞ → ℝ} (j : ι) :
    RayPower W.e (fun g => w (W.hom C lc (v.constr ℝ X) g)) (W.i (v j)) b ↔
      RayPower e w (X j) b := by
  simp only [RayPower,W.letter C lc v X]

end QINilpotent.PaperI.Powers
