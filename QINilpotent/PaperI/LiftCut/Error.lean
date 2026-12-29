module

public import QINilpotent.PaperI.LiftCut.Fields

/-! The central error is a bracket of the lifted primitive with the actual quadratic fluctuation. -/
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

noncomputable def quad (a b : L) : Values H (Hilbert μ) :=
  (h.centred hS law a b).choose

omit [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L] in
theorem quad_real (a b : L) :
    Realises (h.quad hS law a b) (fun ω => ⁅rep (fluct (ψ a)) ω,rep (fluct (ψ b)) ω⁆) :=
  (h.centred hS law a b).choose_spec.1

omit [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L] in
theorem eqn (a b : L) :
    Equation S e (avg ψ) (fluct.comp ψ) a b (fluct (h.quad hS law a b)) :=
  (h.centred hS law a b).choose_spec.2

noncomputable def omega (j : ℕ) (a b : L) :=
  pair (bracket H) (h.lifted hS law hn V hP j) (h.quad hS law a b)

theorem omega_third (j : ℕ) (a b : L) : h.omega hS law hn V hP j a b ∈ third N :=
  (within_map V.mem _).pair_mem ((hn a).bracket_mem (hn b) (h.quad_real hS law a b))

theorem omega_eq (j : ℕ) (a b : L) :
    pair (bracket H) (h.lifted hS law hn V hP j) (fluct (h.quad hS law a b)) =
      h.omega hS law hn V hP j a b := by
  rw [fluct_apply,map_sub,pair_const _ (h.lifted_zero hS law hn V hP j),sub_zero]
  rfl

end MC

end QINilpotent.PaperI.Mark
