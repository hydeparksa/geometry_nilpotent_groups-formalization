module

public import QINilpotent.PaperI.InnerIncrement.Actual
public import QINilpotent.PaperI.SmoothCycle.Cycle

/-! Realisation of the transport and identification of the ordinary rows in the one-third estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)

variable (R : Parallel e (h.rho hS law hn V).rows) (strong : S.Strong)

omit [FiniteDimensional ℝ L] in
theorem MC.row_integral (g : G) (f : Dual ℝ U) (hf : ∀ a v, f (V.act (avg ψ) a v) = 0) :
    R.m (eta V.p ψ) S g f = Scalar.integral e S ((eta V.p ψ).flip f) g := by
  apply R.reverse_row
  rw [Coeff.row,neg_eq_zero]
  exact LinearMap.ext (hf _)

omit [FiniteDimensional ℝ L] in
theorem MC.row_lift (T : FourthAction S) (g : G) (f : Dual ℝ U)
    (hf : ∀ a v, f (V.act (avg ψ) a v) = 0) (α : L →ₗ[ℝ] Fourth μ)
    (ha : ∀ a, embed (α a) = eta V.p ψ a f) :
    embed (Window.increment T e α g) = R.m (eta V.p ψ) S g f := by
  have eq : Window.lower α = (eta V.p ψ).flip f := LinearMap.ext ha
  rw [Window.embed_increment,eq,h.row_integral hS law hn V R g f hf]

end QINilpotent.PaperI.Mark
