module

public import QINilpotent.PaperI.UpperHeat.Impossible
public import QINilpotent.PaperI.UpperReturn.Pullback
public import QINilpotent.PaperI.UpperInitial.Theorem
public import QINilpotent.PaperI.UpperAssembly.Theorem
public import QINilpotent.PaperI.ClassPairs.Theorem

/-! The physical obstruction on an arbitrary chosen list, after pullback to a free stratified group. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Transport Discrepancy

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
variable {ι κ Λ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [Fintype Λ]
universe w
variable (FR : Heat.Input.{0,w})
include Q C h mom FR

set_option maxHeartbeats 800000 in
theorem physical (X : Axis ι κ Λ → L) {γ : ℝ} (hγ : γ ∈ Ico (0:ℝ) 1) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let N := FirstMap.inner (avg θ) I
    let b := V.p.comp (avg θ)
    let w := fun l => errorSize V l e S θ
    ∀ (A : Diagonal T ι) (P : Plan A (Loops.tau V p) κ Λ),
    Traces.radical T = T.first →
    NoPrimitive e S N b T A.d (scalar e S (eta V.p θ)) →
    (∀ j, X j ∈ N) → (∀ j, b (X j) = P.mark j) →
    Initial P (price e X w) γ → False := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill T N b w A P rad ex hx mx initial
  let n := c+m+1
  let W := Geometry.Free.model (Axis ι κ Λ → ℝ) (show 0 < n by unfold n; omega)
  let v := Pi.basisFun ℝ (Axis ι κ Λ)
  have lc : c ≤ n := by unfold n; omega
  have lm : m ≤ n := by unfold n; omega
  have hs := free_comparison Q C h mom W v X lc lm I V hn p kill hx
  have eq : (fun j => V.p (avg θ (X j))) = P.mark := funext mx
  rw [eq] at hs
  obtain ⟨sys⟩ := hs
  have bound := inner_bounds (D := D) C h mom I V hn
  refine impossible W v FR sys (fun l j =>
    (power_on_letter C W v X lc (w := w l) j).mpr (bound.raw l _))
    (free_excluded C W v X lc (P := P) rad ex hx mx) hγ ?_
  rw [free_infima C W v X lc (fun l => Scalar.integral e S ((eta V.p θ).flip l))]
  exact initial

end QINilpotent.PaperI.Upper
