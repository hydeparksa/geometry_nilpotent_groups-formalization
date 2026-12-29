module

public import QINilpotent.PaperI.ChoiceMark.Actual

/-! The horizontal cochain and the central error use only projected fields and fixed square-integrable fields. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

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
variable (Λ : Dual ℝ (ℕ → ℝ))
variable (s : L →ₗ[ℝ] Chains L)

noncomputable def liftAt (M : Space S) :=
  push V.s (primitive law (h.eta_closed hS law hn V) M)

noncomputable def gradAt (M : Space S) :=
  raw V (avg ψ) M (primitive law (h.eta_closed hS law hn V) M) (fluct.comp ψ)

noncomputable def horizontal (M : Space S) :=
  corr (avg ψ) (liftAt hS law h hn V M) (gradAt hS law h hn V M) (fluct.comp ψ)

noncomputable def errorAt (M : Space S) (a b : L) :=
  pair (bracket H) (liftAt hS law h hn V M) (h.quad hS law a b)

theorem lift_projected : Projected e (liftAt hS law h hn V) :=
  (compatibility law (h.eta_closed hS law hn V)).push_by V.s

theorem grad_projected (a : L) : Projected e (fun M => gradAt hS law h hn V M a) :=
  ((Projected.fixed e (push V.p (fluct (ψ a)))).sub
    ((compatibility law (h.eta_closed hS law hn V)).push_by (V.act (avg ψ) a))).push_by V.s

theorem horizontal_readable : Readable e (horizontal hS law h hn V) := by
  apply Readable.linear
  intro a
  have p := lift_projected hS law h hn V
  have q := (grad_projected hS law h hn V a).add (p.push_by (bracket H (avg ψ a)))
  exact (p.pair_fixed (bracket H) (fluct (ψ a))).sub
    (Readable.smul (1/2) (p.pair_both (bracket H) q))

theorem error_readable (s : L →ₗ[ℝ] Chains L) :
    Readable e (fun M => (read (errorAt hS law h hn V M)).comp s) := by
  apply Readable.linear
  intro a
  simp only [LinearMap.comp_apply,read_apply]
  apply Readable.sum (s a).support (A := fun i M => s a i • errorAt hS law h hn V M i.1 i.2)
  exact fun i _ => Readable.smul _
    ((lift_projected hS law h hn V).pair_fixed (bracket H) (h.quad hS law i.1 i.2))

noncomputable def full : Entry e S (L →ₗ[ℝ] H) :=
  ⟨avg ψ,fun M => horizontal hS law h hn V M - (read (errorAt hS law h hn V M)).comp s,
    (horizontal_readable hS law h hn V).sub (error_readable hS law h hn V s)⟩

end QINilpotent.PaperI.Choices
