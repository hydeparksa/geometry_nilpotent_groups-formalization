module

public import QINilpotent.PaperI.CycleNormal.Equations

/-! After the scalar diagonalisation only the individual scalar limits of le:cycle are needed. -/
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
namespace Diagonal
variable (D : Diagonal V f n)

theorem in_nullRows (scalar : ∀ i z, boundary e z = 0 →
    Tendsto (fun j => ⟪h.prim hS law hn V hP j (D.x i),read (D.area hS law h i) z⟫)
      atTop (𝓝 0)) :
    f ∈ nullRows e (h.omega hS law hn V hP) := by
  intro z hz
  simp only [D.omega_chain hS law h hn hP]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun i _ => scalar i z hz)

end Diagonal

theorem MC.vanishes (separate : ∀ x ∈ third N, x ≠ 0 →
    ∃ (g : Dual ℝ H) (m : ℕ) (D : Diagonal V g m), g x ≠ 0 ∧
      ∀ i z, boundary e z = 0 →
        Tendsto (fun j => ⟪h.prim hS law hn V hP j (D.x i),read (D.area hS law h i) z⟫)
          atTop (𝓝 0)) :
    Vanishes e (h.omega hS law hn V hP) := by
  refine vanishes_by_detection (h.omega_third hS law hn V hP) ?_
  intro x hx hne
  obtain ⟨g,m,D,hg,hs⟩ := separate x hx hne
  exact ⟨g,D.in_nullRows hS law h hn hP hs,hg⟩

end QINilpotent.PaperI.Mark
