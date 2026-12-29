module

public import QINilpotent.PaperI.MarkSmall.Compare

/-! The ordinary first marking computed on the intrinsic primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (V : Piece N (second N) U)
    (p : H →ₗ[ℝ] Y) (kill : ∀ a b : H, p ⁅a,b⁆ = 0)

include hn kill

theorem Attains.project (a : L) :
    push (p.comp V.s) (eta V.p ψ a) = push p (fluct (ψ a)) :=
  (hn a).push_eq (f := (p.comp V.s).comp V.p) (g := p) (V.descend p (kill_second p kill N))

theorem MC.rho_zero [LieModule.IsNilpotent H H] (a : L) (v : U) :
    (p.comp V.s) ((h.rho hS law hn V).r a v) = 0 := action_zero (avg ψ) V p kill a v

end QINilpotent.PaperI.Mark
