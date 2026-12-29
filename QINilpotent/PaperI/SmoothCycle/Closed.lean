module

public import QINilpotent.PaperI.SmoothOrbit.Window
public import QINilpotent.PaperI.LiftMain.Conclusion

/-! The projected increment is canonical. Its velocity is centred and weakly closed. -/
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
variable (i : Fin n) (α : L →ₗ[ℝ] Fourth μ)
    (ha : ∀ a, embed (α a) = D.alpha (ψ := ψ) i a)

include ha

include hS in
omit [IsTopologicalGroup G] [TopologicalSpace G] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ U] [LieModule.IsNilpotent H H] in
theorem reduced : Window.Reduced S α := by
  intro x
  rw [ha]
  exact eta_centred hS V.p x (D.x i)

include C hS h hn reg in
omit [FiniteDimensional ℝ L] in
theorem closed_lift : Scalar.Closed S e (Window.lower α) := by
  have eq : Window.lower α = D.alpha (ψ := ψ) i := LinearMap.ext ha
  rw [eq]
  exact D.closed hS C.smooth h hn reg i

include C hS strong h hn reg in
theorem all_windows (ht : Window.ThirdGrowth R e α) (X : Set L) (hx : X.Finite) :
    Nonempty (Window R e α X) :=
  ht.window C strong (D.closed_lift hS C h hn reg i α ha) (D.reduced hS i α ha) X hx

end Diagonal

end QINilpotent.PaperI.Mark
