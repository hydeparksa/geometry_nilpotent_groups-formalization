module

public import QINilpotent.PaperI.UpperTwo.Margin

/-! Paper I §14, eq:altpassive. Varying both lifts gives the two conclusions for the entire residual spaces. -/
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
include Q C h mom

omit Q C h mom in
theorem tau_skew {H U : Type*} [LieRing H] [LieAlgebra ℝ H] [AddCommGroup U]
    [Module ℝ U] {I : LieIdeal ℝ H} (V : Piece I (second I) U) (p : Dual ℝ H)
    (x y : U) : Loops.tau V p x y = -Loops.tau V p y x := by
  change p ⁅V.s x,V.s y⁆ = -p ⁅V.s y,V.s x⁆
  rw [← map_neg,lie_skew]

theorem altpassive :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    ∀ (A : Diagonal T ι),
    HiddenPowers A (b.D C) (b.DOver V C T.first) (b.DOver V C T.common)
      (fun l => errorSize V l e S θ) →
    Passive (residual S θ V C b) T.first (Loops.tau V p) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill T b A rates P R le sub zero
  have rays := pair_rays Q C h mom le I V hn p kill A rates sub zero
  have bounds := inner_bounds (D := D) C h mom I V hn
  have power (K : Submodule ℝ U) (l : Dual ℝ U) :
      (∀ X ∈ FirstMap.over (avg θ) V K, RayGain e (errorSize V l e S θ) X) →
        GainOn (b.DOver V C K) (errorSize V l e S θ) :=
    ((bounds.length l).restrict (show b.DOver V C K ≤ b.D C from fun _ hg => hg.1)).strict
      (C := C) (C.exp_mem (b.over_closed V K))
  constructor
  · intro x hx
    refine mem_orth.mpr fun y hy => ?_
    obtain ⟨Y,rfl⟩ := b.marking_onto V y
    exact mem_remaining.mp hx ((Loops.tau V p).flip (V.p (avg θ Y.val)))
      (power P _ (fun X hX => (rays X hX _ ⟨Y.property,hy⟩).1))
  apply perp_swap (tau_skew V p)
  intro x hx
  refine mem_orth.mpr fun y hy => ?_
  obtain ⟨Y,rfl⟩ := b.marking_onto V y
  exact mem_remaining.mp hx ((Loops.tau V p).flip (V.p (avg θ Y.val)))
    (power R _ (fun X hX => (rays _ ⟨Y.property,hy⟩ X hX).2))

end QINilpotent.PaperI.Upper
