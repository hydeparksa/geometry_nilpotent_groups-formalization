module

public import QINilpotent.PaperI.MarkPiece.Mean

/-! The twisted first fluctuation has a unique primitive on the prescribed common cuts. -/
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
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)

namespace MC

noncomputable def rho : Coeff e U :=
  V.coeff (avg ψ) (h.in_second hS law hn)

omit [FiniteDimensional ℝ L] in
theorem eta_closed : (h.rho hS law hn V).rows.Closed S (eta V.p ψ) :=
  h.closed hS law hn V.p _ V.kill (fun a x hx => (V.act_proj (avg ψ) a x hx).symm)

include hP in
theorem unique_primitive :
    ∃! p : ℕ → Values U (Hilbert μ),
      ∀ j f, (h.rho hS law hn V).rows.Solves (P j) (eta V.p ψ) (p j) f :=
  primitives law (h.eta_closed hS law hn V) hP

noncomputable def prim : ℕ → Values U (Hilbert μ) :=
  (h.unique_primitive hS law hn V hP).exists.choose

theorem solves (j : ℕ) (f : Dual ℝ U) :
    (h.rho hS law hn V).rows.Solves (P j) (eta V.p ψ) (h.prim hS law hn V hP j) f :=
  (h.unique_primitive hS law hn V hP).exists.choose_spec j f

end MC

end QINilpotent.PaperI.Mark
