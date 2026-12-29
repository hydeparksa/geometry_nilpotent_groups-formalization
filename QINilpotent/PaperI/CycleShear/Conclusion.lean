module

public import QINilpotent.PaperI.CycleShear.Area

/-! The whole central error vanishes on cycles under the scalar window estimates. -/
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
    [FiniteDimensional ℝ W] {V : Piece N (second N) U} (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable {f : Dual ℝ H} {n : ℕ}

variable (R : FourthAction S) (strong : S.Strong) (hc : Central N)

def RowWindows (R : FourthAction S) (e : ExpChart G L) (ψ : L →ₗ[ℝ] Values H (Hilbert μ))
    (V : Piece N (second N) U) (D : Diagonal V f n) :=
  ∀ i, ∃ α B : L →ₗ[ℝ] Fourth μ,
    (∀ a, embed (α a) = D.alpha (ψ := ψ) i a) ∧
    (∀ a, embed (B a) = D.passive (ψ := ψ) i a) ∧
    ∀ X : Set L, X.Finite → Nonempty (Window R e α X)

def Tested (R : FourthAction S) (e : ExpChart G L) (ψ : L →ₗ[ℝ] Values H (Hilbert μ))
    (V : Piece N (second N) U) :=
  ∀ x ∈ third N, x ≠ 0 →
    ∃ (g : Dual ℝ H) (m : ℕ) (D : Diagonal V g m), g x ≠ 0 ∧
      (∀ i a v, D.x i (V.act (avg ψ) a v) = 0) ∧ RowWindows R e ψ V D

include strong hc in
theorem MC.cycles_of_windows (test : Tested R e ψ V) :
    Vanishes e (h.omega hS law hn V hP) := by
  apply h.vanishes hS law hn hP
  intro x hx hne
  obtain ⟨g,m,D,hg,reg,win⟩ := test x hx hne
  refine ⟨g,m,D,hg,fun i z hz => ?_⟩
  obtain ⟨α,B,ha,hb,ws⟩ := win i
  exact D.cycle_limit hS law h hn hP hc reg i α B ha hb strong R z hz
    (ws _ (((Chain.indices z).finite_toSet.image Chain.direction).insert _)).some

end QINilpotent.PaperI.Mark
