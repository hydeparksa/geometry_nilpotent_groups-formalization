module

public import QINilpotent.PaperI.LiftCut.Error

/-! Paper I §17, eq:cuteq with an exact identity prior to the strong limit. -/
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
variable (hS : Stationary S) {c : ℕ} (C : CentralFiltration e c) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
namespace MC
variable (strong : S.Strong) (hc : Central N)

include strong hc

theorem cuteq (j : ℕ) (a b : L) :
    der (avg ψ) e a b (h.approx hS C.smooth hn V hP j) =
      pair (bracket H) (cut (P j) (fluct (ψ a))) (cut (P j) (fluct (ψ b))) -
        h.omega hS C.smooth hn V hP j a b := by
  rw [← h.omega_eq hS C.smooth hn V hP]
  exact der_cut C (avg ψ) strong hc (P j) (within_map V.mem _)
    (h.lifted_der hS C.smooth hn V hP j) (h.in_second hS C.smooth hn a b)
    (h.eqn hS C.smooth a b) (lift_cut V (h.prim_cut hS C.smooth hn V hP j))
    (lift_error V (v := fluct.comp ψ) hn)

theorem cuteq_limit (a b : L) (f : H →ₗ[ℝ] ℝ) :
    Tendsto (fun j => f (der (avg ψ) e a b (h.approx hS C.smooth hn V hP j) +
      h.omega hS C.smooth hn V hP j a b)) atTop
        (𝓝 (f (avg ψ (e.ad a b) - ⁅avg ψ a,avg ψ b⁆))) := by
  simp only [h.cuteq hS C hn V hP strong hc,sub_add_cancel,h.curvature hS C.smooth]
  exact limit_both (bracket H) hP (fluct_zero hS _) (fluct_zero hS _) f

end MC

end QINilpotent.PaperI.Mark
