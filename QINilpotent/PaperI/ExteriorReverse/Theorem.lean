module

public import QINilpotent.PaperI.ExteriorReverse.Step

/-! The pure power of the auxiliary inner letter in the nonzero case.
Its length pays for precisely the specified number of exterior shifts. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {R : FourthAction S}
    {X Y : L} {u : Fourth μ} {d : L →ₗ[ℝ] Fourth μ}
open Detection Loops Transport
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
    {I : LieIdeal ℝ M} {V : Piece I (Mark.second I) U} {p : Dual ℝ M}
    {n : ℕ} {A : Ordered.Diagonal (Detection.tensor V p) (Fin n)} {i : Fin n}
    (m : Measurement V p A (Mark.avg θ) X i)
    (kill : ∀ a ∈ Detection.fourth I, p a = 0)
    (mc : MC e S θ) (hn : Attains I θ)
    (hs : Stationary S) (law : smoothLaw e)
    (good : ∀ z, Well (fluct (θ z)))
variable (hy : Y ∈ FirstMap.inner (Mark.avg θ) I)
    {r : ℝ} (pass : V.p (Mark.avg θ Y) - r • A.s i ∈ (Detection.tensor V p).common)
    (strong : S.Strong) (hc : Central I)
    (image : ∀ a v, V.act (Mark.avg θ) a v ∈ (Detection.tensor V p).first)
variable [LieModule.IsNilpotent M M] {c : ℕ} (C : CentralFiltration e c)
variable (P : Spatial S) {b : ℝ} (h₀ : 0 < b) (coeff : m.coeff ≠ 0)
    {cut : ℕ → Space S} (common : Common e cut)
namespace Measurement

include good hy strong image P h₀ coeff common

theorem thirdE (J : Parallel e (mc.rho hs C.smooth hn V).rows) (step : ℕ) :
    PairPower C step Y X (b*m.k+1) b (regular e S θ V (A.x i)) (integral_continuous strong) := by
  intro k W v lc lm _ _ _ _ ν _ _ _ _ hν π σ u
  let Z := fun j : Bool => cond j X Y
  let w := fun j : Bool => cond j b (b*m.k+1)
  have pos (j : Bool) : 0 < w j := by
    cases j
    · change 0 < b*m.k+1
      positivity
    · exact h₀
  have x : Corresponds W.e σ π e (W.i (v true)) X b := maps_letter C W v lc Z w pos true
  have y : Corresponds W.e σ π e (W.i (v false)) Y (b*m.k+1) :=
    maps_letter C W v lc Z w pos false
  obtain ⟨_,_,t⟩ := weighted_shrinks W.substitution v w pos
  exact m.reverse_list mc hn hs good hy strong image C P (W.cont _ _ _) t hν W.H x y h₀ coeff
    common J

end Measurement

end Exterior

end QINilpotent.PaperI
