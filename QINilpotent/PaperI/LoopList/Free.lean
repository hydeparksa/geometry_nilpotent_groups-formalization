module

public import QINilpotent.PaperI.LoopList.Construction
public import QINilpotent.PaperI.LoopMark.Actual
public import QINilpotent.PaperI.PowerList.Physical

/-! Two-marking trials and systems for arbitrary finite lists in the inner algebra. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : F.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    {k : ℕ} (W : Geometry.Free.Model P k) (v : Basis ι ℝ P) (X : ι → L) (lc : c ≤ k) (lm : m ≤ k)

include Q C h mom lm lc

theorem free_trial :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (M₀ : SecondMark e I (avg θ)) (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (_hx : ∀ j, X j ∈ FirstMap.inner (avg θ) I),
    let r := W.hom C lc (v.constr ℝ X)
    Nonempty (Trial (action S r) W.e (fun j => W.i (v j))
      (fun j => V.p (avg θ (X j))) (fun j => reader V p (M₀.ref (X j))) (tensor V p)
      (fun l g => Scalar.integral e S ((eta V.p θ).flip l) (r g))
      (fun x g => price e F M₀.ref V.p V.s (secondRow V p x) (r g))) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn M₀ p kill hx
  exact trial Q C h mom W.H v (W.letter C lc v X)
    (W.cont _ _ _) (W.cont D lm (v.constr ℝ (fun j => M₀.ref (X j))))
    I V hn M₀ p kill hx (W.letter D lm v (fun j => M₀.ref (X j)))

theorem free_system :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ z ∈ fourth I, p z = 0)
      (_hx : ∀ j, X j ∈ FirstMap.inner (avg θ) I),
    let r := W.hom C lc (v.constr ℝ X)
    Nonempty (System (action S r) W.e (fun j => W.i (v j))
      (fun j => V.p (avg θ (X j))) (tensor V p)
      (fun l g => Scalar.integral e S ((eta V.p θ).flip l) (r g))) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill hx
  obtain ⟨M₀⟩ := second_mark D C h I V hn
  obtain ⟨t⟩ := free_trial Q C h mom W v X lc lm I V hn M₀ p kill hx
  exact ⟨t.toSystem⟩

end QINilpotent.PaperI.Loops
