module

public import QINilpotent.PaperI.SmoothCycle.Closed

/-! Paper I §17, le:cycle, using the two dyadic moment bounds from th:third. -/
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
    [FiniteDimensional ℝ W] {V : Piece N (second N) U} (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable {f : Dual ℝ H} {n : ℕ}

variable (R : FourthAction S) (strong : S.Strong) (hc : Central N)

namespace Diagonal
variable (D : Diagonal V f n) (reg : ∀ i a v, D.x i (V.act (avg ψ) a v) = 0)

include hP hc strong reg in
theorem le_cycle (i : Fin n) (α B : L →ₗ[ℝ] Fourth μ)
    (ha : ∀ a, embed (α a) = D.alpha (ψ := ψ) i a)
    (hb : ∀ a, embed (B a) = D.passive (ψ := ψ) i a)
    (ht : Window.ThirdGrowth R e α) (z : Chains L) (hz : boundary e z = 0) :
    Tendsto (fun j => ⟪h.prim hS C.smooth hn V hP j (D.x i),read (D.area hS C.smooth h i) z⟫)
      atTop (𝓝 0) :=
  D.cycle_limit hS C.smooth h hn hP hc reg i α B ha hb strong R z hz
    (D.all_windows hS C h hn R strong reg i α ha ht _
      (((Chain.indices z).finite_toSet.image Chain.direction).insert _)).some

end Diagonal

def ThirdRows (R : FourthAction S) (e : ExpChart G L) (ψ : L →ₗ[ℝ] Values H (Hilbert μ))
    (V : Piece N (second N) U) (D : Diagonal V f n) :=
  ∀ i, ∃ α B : L →ₗ[ℝ] Fourth μ,
    (∀ a, embed (α a) = D.alpha (ψ := ψ) i a) ∧
    (∀ a, embed (B a) = D.passive (ψ := ψ) i a) ∧
    Window.ThirdGrowth R e α

def Detection (R : FourthAction S) (e : ExpChart G L) (ψ : L →ₗ[ℝ] Values H (Hilbert μ))
    (V : Piece N (second N) U) :=
  ∀ x ∈ third N, x ≠ 0 →
    ∃ (g : Dual ℝ H) (m : ℕ) (D : Diagonal V g m), g x ≠ 0 ∧
      (∀ i a v, D.x i (V.act (avg ψ) a v) = 0) ∧ ThirdRows R e ψ V D

include strong hc in
theorem MC.cycles_of_growth (test : Detection R e ψ V) :
    Vanishes e (h.omega hS C.smooth hn V hP) := by
  apply h.cycles_of_windows hS C.smooth hn hP R strong hc
  intro x hx hne
  obtain ⟨g,m,D,hg,reg,rows⟩ := test x hx hne
  refine ⟨g,m,D,hg,reg,fun i => ?_⟩
  obtain ⟨α,B,ha,hb,ht⟩ := rows i
  exact ⟨α,B,ha,hb,D.all_windows hS C h hn R strong reg i α ha ht⟩

end QINilpotent.PaperI.Mark
