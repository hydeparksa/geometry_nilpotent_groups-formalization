module

public import QINilpotent.PaperI.UpperScalar.Positive

/-! Connecting the transport conclusion of §12 to the scalar forms of §§13–15. The excluded line is the line of the new diagonal form. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Traces Transport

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
include Q C h mom

theorem scalar_results :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let b := h.firstMap D C I hn
    let T := tensor V p
    let m₀ := V.p.comp (avg θ)
    let N := FirstMap.inner (avg θ) I
    let f := scalar e S (eta V.p θ)
    Outcome e S N m₀ T (V.act (avg θ)) (b.D C) (b.DOver V C T.first)
      (b.DOver V C (radical T)) f →
    Kernels.Inputs T e S N m₀ (b.D C) (b.DOver V C T.first) f ∧
    (∀ a x, V.act (avg θ) a x ∈ T.first) ∧
    ∀ {n : ℕ} (A : Diagonal T (Fin n)),
      NoPrimitive e S N m₀ T A.d f ∧
      HiddenPowers A (b.D C) (b.DOver V C T.first) (b.DOver V C T.common)
        (fun l => errorSize V l e S θ) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill b T m₀ N f out
  obtain ⟨n,B,ex⟩ := out.diagonal
  obtain ⟨⟨A⟩,rad⟩ := th_diag Q C h mom I V hn p kill B out.reduced out.rates ex
  have lin := fun {n : ℕ} (A : Diagonal T (Fin n)) =>
    out.zero _ (diagonal_positive A rad)
  have rates := out.rates
  change radical T = T.first at rad
  rw [rad] at rates
  refine ⟨⟨⟨n,⟨A⟩⟩,rad,rates,A.d,A.passive,lin A⟩,
    fun a x => rad ▸ out.action a x,fun A => ⟨lin A,?_⟩⟩
  exact hidden_powers Q C h mom I V hn p kill A rad rates

end QINilpotent.PaperI.Upper
