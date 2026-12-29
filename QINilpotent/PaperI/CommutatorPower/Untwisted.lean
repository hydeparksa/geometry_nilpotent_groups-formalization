module

public import QINilpotent.PaperI.CommutatorPower.Weights

/-! Rows annihilating the action give ordinary additive cocycles on the entire source. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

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
variable {c : ℕ} (C : CentralFiltration e c) (b : FirstMap e (avg ψ) N)
    (T₀ : Spatial S) (f : Dual ℝ U) (mom : ∀ a l, PolyMoments μ (eta V.p ψ a l))

include hS law h hn V hP R strong

theorem error_additive (hf : f ∈ (actionRange (avg ψ) V).dualAnnihilator) (x y : G) :
    Scalar.integral e S ((eta V.p ψ).flip f) (x*y) =
      Scalar.integral e S ((eta V.p ψ).flip f) x +
        S.T x (Scalar.integral e S ((eta V.p ψ).flip f) y) := by
  have hh (g : G) : (h.rho hS law hn V).rows.s (e.exp.symm g) f = 0 := by
    rw [Coeff.row,neg_eq_zero]
    apply LinearMap.ext
    intro v
    exact (Submodule.mem_dualAnnihilator _).mp hf _
      (le_iSup (fun X => LinearMap.range (V.act (avg ψ) X)) (e.exp.symm g)
        (LinearMap.mem_range_self _ v))
  rw [← R.on_row _ (hh (x*y)),h.forward hS law hn V hP R strong,
    R.fixed_log _ (hh x⁻¹),R.on_row _ (hh x),R.on_row _ (hh y)]

end QINilpotent.PaperI.Scaling
