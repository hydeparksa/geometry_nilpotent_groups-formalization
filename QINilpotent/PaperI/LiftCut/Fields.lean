module

public import QINilpotent.PaperI.LiftCut.Layers

/-! The actual cut primitive lifted by one fixed section of the first layer. -/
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

noncomputable def lifted (j : ℕ) := push V.s (h.prim hS law hn V hP j)
noncomputable def grad (j : ℕ) :=
  raw V (avg ψ) (P j) (h.prim hS law hn V hP j) (fluct.comp ψ)

theorem lifted_der (j : ℕ) :
    Derivative S e (h.lifted hS law hn V hP j) (h.grad hS law hn V hP j) := by
  intro a f
  have hh := (h.solves hS law hn V hP j (f.comp V.s)).2 a
  rw [Rows.target_apply,Coeff.on_row,← sub_eq_add_neg] at hh
  exact hh

theorem prim_cut (j : ℕ) : cut (P j) (h.prim hS law hn V hP j) = h.prim hS law hn V hP j :=
  cut_eq fun f => (h.solves hS law hn V hP j f).1

theorem lifted_zero (j : ℕ) : mean μ (h.lifted hS law hn V hP j) = 0 :=
  (hS.iff_centred _).mp fun f => (hP.cut j).free (h.solves hS law hn V hP j (f.comp V.s)).1

noncomputable def approx (j : ℕ) :=
  corr (avg ψ) (h.lifted hS law hn V hP j) (h.grad hS law hn V hP j) (fluct.comp ψ)

theorem approx_second (j : ℕ) (x : L) : h.approx hS law hn V hP j x ∈ second N :=
  lift_second V (v := fluct.comp ψ) hn x

omit [FiniteDimensional ℝ W] in
theorem approx_projection (j : ℕ) (x : L) :
    T.p (h.approx hS law hn V hP j x) = h.correction hS law hn V T hP j x :=
  lift_projection V T (v := fluct.comp ψ) (h.prim_cut hS law hn V hP j) hn x

end MC

end QINilpotent.PaperI.Mark
