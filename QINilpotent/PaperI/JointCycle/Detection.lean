module

public import QINilpotent.PaperI.JointCycle.Maximal

/-! A separating family of ambient one-third windows yields detection for the cycle argument. No uniformity in the choice of diagonal form is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} (P : Spatial S) (strong : S.Strong)
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {M : Type*} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
    [LieModule.IsNilpotent M M]
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {ψ : L →ₗ[ℝ] Values M (Hilbert μ)} {I : LieIdeal ℝ M} {V : Piece I (second I) U}
    (hS : Stationary S) {c : ℕ} (C : CentralFiltration e c)
    (h : MC e S ψ) (hn : Attains I ψ)
    (mom : ∀ a l, All (eta V.p ψ a l))
    {f : Dual ℝ M} {n : ℕ}

open Detection Kernels
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {W : Piece (third I) (Detection.fourth I) Z}

def MaximalWindows (e : ExpChart G L) (S : Action G (Hilbert μ))
    (ψ : L →ₗ[ℝ] Values M (Hilbert μ)) (V : Piece I (second I) U)
    (W : Piece (third I) (Detection.fourth I) Z) :=
  ∀ q : Dual ℝ Z, q ≠ 0 → Maximal (tensor V W.p) q →
    let T := tensor V (q.comp W.p)
    (∀ a v, V.act (avg ψ) a v ∈ T.first) ∧
    ∃ (m : ℕ) (D : Ordered.Diagonal T (Fin m)),
      ∀ i : Fin m, Windows e S ((eta V.p ψ).flip (D.x i))

include P strong hS C h hn mom in
theorem detection (R : FourthAction S) (hc : Central I) (win : MaximalWindows e S ψ V W) :
    Mark.Detection R e ψ V := by
  intro x hx hne
  obtain ⟨q,hq,max,ne⟩ := separates V W hc hx hne
  obtain ⟨image,m,D,hw⟩ := win q hq max
  let A := Exterior.lifted V (q.comp W.p) D (kills_fourth W q)
  have reg := Exterior.lifted_zero V (q.comp W.p) (kills_fourth W q) D (avg ψ) image
  exact ⟨q.comp W.p,m,A,ne,reg,third_rows P strong hS C h hn mom A reg hw R⟩

end QINilpotent.PaperI.OneThird
