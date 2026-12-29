module

public import QINilpotent.PaperI.AmbiguityPair.OffDiagonal

/-! The coefficient of a lift on the kernel of an active row is independent of both choices. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ χ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable {f : Dual ℝ H} {n : ℕ} (D : Diagonal V f n) (hc : Central N)
    (i : Fin n) {Y : L} (hy : Y ∈ FirstMap.inner (avg ψ) N)
variable (strong : S.Strong) (x : RayPower e (errorSize V (D.x i) e S ψ) Y (1/4))
    (y : RayPower e (errorSize V (D.y i) e S ψ) Y (7/10))
    (Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (correct : ∀ t a, Tendsto t atTop (𝓝 a) → Λ t = a)
    {B : L →ₗ[ℝ] H} (b : h.Matches hS law hn V T hP Λ B)
include b hc hy strong x y correct

omit [FiniteDimensional ℝ W] in
theorem coefficient :
    D.row i (B Y - avg ψ Y) =
      Threshold.limit e S Y (eta V.p ψ Y (D.x i)) (eta V.p ψ Y (D.y i)) := by
  have he := (b Y).2 ((D.row i).comp T.s)
  rw [LinearMap.comp_apply,T.descend _ (row_kills V D hc i) _ (b Y).1] at he
  rw [he]
  apply correct
  simp_rw [offdiag hS law h hn V T hP D hc i hy]
  exact limit_of_powers (α := (eta V.p ψ).flip (D.x i)) (β := (eta V.p ψ).flip (D.y i))
    strong (a := 1/4) (b := 7/10) (by norm_num) (by norm_num) (by norm_num) x y
    hP (eta_centred hS V.p Y (D.y i))
      (fun j => h.inner_deriv hS law hn V hP hy (D.x i) j)

end QINilpotent.PaperI.Ambiguity
