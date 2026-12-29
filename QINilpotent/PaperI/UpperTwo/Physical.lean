module

public import QINilpotent.PaperI.UpperTwo.Return

/-! The opposite-letter gain on the actual inner flows, for a pair of nested residual spaces with a common margin. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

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
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

include Q C h mom in
set_option maxHeartbeats 800000 in
theorem physical_two (X : Bool → L) {K N : Submodule ℝ U} {q : ℝ} (low : 8/9 < q)
    (up : q < 1) (le : K ≤ N) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let τ := Loops.tau V p
    let y := fun j => V.p (avg θ (X j))
    ∀ (A : Diagonal T ι),
    HiddenPowers A (b.D C) (b.DOver V C T.first) (b.DOver V C T.common) w →
    (∀ j, X j ∈ FirstMap.over (avg θ) V T.first) →
    K ≤ orth τ N → (∀ x ∈ K, τ x (y false) = 0) →
    (∀ l ∈ K.dualAnnihilator, RayPower e (w l) (X false) (2*q-1)) →
    (∀ l ∈ N.dualAnnihilator, RayPower e (w l) (X true) (2*q-1)) →
    ∀ j, RayGain e (w (τ.flip (y j))) (X (!j)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill T b w τ y A rates hx zero mark large small j
  let n := c+m+1
  let W := Geometry.Free.model (Bool → ℝ) (show 0 < n by unfold n; omega)
  let v := Pi.basisFun ℝ Bool
  have lc : c ≤ n := by unfold n; omega
  have lm : m ≤ n := by unfold n; omega
  obtain ⟨sys⟩ := free_comparison Q C h mom W v X lc lm I V hn p kill (fun j => (hx j).1)
  let r := W.hom C lc (v.constr ℝ X)
  let u := fun l g => Scalar.integral e S ((eta V.p θ).flip l) (r g)
  have bound := inner_bounds (D := D) C h mom I V hn
  have onS : e.matches (b.DOver V C T.first) (FirstMap.over (avg θ) V T.first) :=
    C.exp_mem (b.over_closed V _)
  have two : Two A W.e u (fun j => W.i (v j)) y τ K N q := by
    refine ⟨low,up,le,zero,mark,fun j => (hx j).2,?_,?_,?_,?_⟩
    · exact fun l j => (power_on_letter C W v X lc (w := w l) j).mpr (bound.raw l _)
    · exact fun l hl => (power_on_letter C W v X lc (w := w l) false).mpr (large l hl)
    · exact fun l hl => (power_on_letter C W v X lc (w := w l) true).mpr (small l hl)
    intro k j
    apply (power_on_letter C W v X lc (w := w (A.coordinates.r k)) j).mpr
    rcases k with i|i
    · obtain ⟨s,hs,hs',reg⟩ := rates.passive
      exact ((reg i).ray onS (hx j) hs).raise hs'.le
    exact (rates.measured i (3/4) (by norm_num)).ray onS (hx j) (by norm_num [passiveCost])
  have letters := weighted_letters W.substitution v (lengths q) two.pos
  obtain ⟨z,hz,hz',pw⟩ := two.gains W.H v sys letters j
  exact ⟨z,hz,hz',(power_on_letter C W v X lc (w := w (τ.flip (y j))) (!j)).mp pw⟩

end QINilpotent.PaperI.Upper
