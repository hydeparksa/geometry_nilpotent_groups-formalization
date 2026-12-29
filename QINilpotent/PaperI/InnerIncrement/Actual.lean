module

public import QINilpotent.PaperI.InnerIncrement.Untwisted

/-! Paper I §2, eq:reversed in the coordinates of the attained first quotient. -/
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

namespace MC

include strong hP

theorem reversed (g k : G) (f : Dual ℝ U) :
    R.m (eta V.p ψ) S (g*k) f =
      R.m (eta V.p ψ) S g (R.T k f) + S.T g (R.m (eta V.p ψ) S k f) :=
  R.reversed strong (eta_centred hS V.p) hP (h.solves hS law hn V hP) g k f

theorem forward (g k : G) (f : Dual ℝ U) :
    R.c (eta V.p ψ) S (g*k) f =
      R.c (eta V.p ψ) S g f + S.T g (R.c (eta V.p ψ) S k (R.T g⁻¹ f)) :=
  R.cocycle strong (eta_centred hS V.p) hP (h.solves hS law hn V hP) g k f

theorem physical (g : G) (x : L) (f : Dual ℝ U) :
    HasDerivAt (fun t : ℝ => R.m (eta V.p ψ) S (g * e.exp (t • x)) f)
      (S.T g (eta V.p ψ x f) - R.m (eta V.p ψ) S g (f.comp (V.act (avg ψ) x))) 0 := by
  have hh := R.physical strong (eta_centred hS V.p) hP (h.solves hS law hn V hP) g x f
  change HasDerivAt _ (_ + R.reverse strong (eta V.p ψ) g _) _ at hh
  rw [Coeff.row,map_neg,← sub_eq_add_neg] at hh
  exact hh

variable {c : ℕ} (C : CentralFiltration e c) (b : FirstMap e (avg ψ) N)

theorem inner_additive (g k : G) (hk : k ∈ b.D C) (f : Dual ℝ U) :
    R.m (eta V.p ψ) S (g*k) f =
      R.m (eta V.p ψ) S g f + S.T g (R.m (eta V.p ψ) S k f) :=
  R.additive strong (eta_centred hS V.p) hP (h.solves hS law hn V hP) g k
    (by rw [h.inner_row hS law hn V ((b.mem_D C _).mp hk)])

omit strong hP in
theorem inner_restriction (g : G) (hg : g ∈ b.D C) (f : Dual ℝ U) :
    R.c (eta V.p ψ) S g f = Scalar.integral e S ((eta V.p ψ).flip f) g ∧
    R.m (eta V.p ψ) S g f = Scalar.integral e S ((eta V.p ψ).flip f) g := by
  have hz : (h.rho hS law hn V).rows.s (e.exp.symm g) f = 0 := by
    rw [h.inner_row hS law hn V ((b.mem_D C _).mp hg)]
  exact ⟨R.on_row g hz,R.reverse_row g hz⟩

end MC

end QINilpotent.PaperI.Mark
