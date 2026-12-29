module

public import QINilpotent.PaperI.DetectRays.Actual
public import QINilpotent.PaperI.MotionOver.Restriction

/-! On the inner subgroup the qualitative sublinearity and the chord bound apply to the same scalar integral. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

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
variable {c : ℕ} (C : CentralFiltration e c) (b : FirstMap e (avg ψ) N)
    (T₀ : Spatial S) (f : Dual ℝ U) (mom : ∀ a l, PolyMoments μ (eta V.p ψ a l))
variable {X Y : L}

include hS law h hn V hP strong R T₀ mom C b in
theorem inner_gain_of_chord (hy : Y ∈ FirstMap.inner (avg ψ) N)
    (ch : ChordSmall μ (fun r => ⇑(Scalar.integral e S ((eta V.p ψ).flip f)
      (e.exp (r • Y))))) :
    Below 1 (fun r => errorSize V f e S ψ (e.exp (r • Y))) := by
  let α := (eta V.p ψ).flip f
  have hh (t : ℝ) : HasMoments μ ⇑(Scalar.integral e S α (e.exp (t • Y))) :=
    integral_all (α := α) T₀ strong (fun a => (mom a f).all) _
  apply ch.gain hh
  have hl := error_little hS law h hn V hP R strong C b T₀ f mom hy
  have he (t : ℝ) : R.c (eta V.p ψ) S (e.exp (t • Y)) f = Scalar.integral e S α
      (e.exp (t • Y)) :=
    (h.inner_restriction hS law hn V R C b _ ((b.exp_mem C _).mpr
      (Submodule.smul_mem _ t hy)) f).1
  simp_rw [he] at hl
  exact hl

omit [FiniteDimensional ℝ U] [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] in
theorem scalar_row (hn : Attains N ψ) (l : Dual ℝ H) (kill : ∀ a b : H, l ⁅a,b⁆ = 0) :
    (eta V.p ψ).flip (l.comp V.s) = (fluct.comp ψ).flip l := by
  apply LinearMap.ext
  intro a
  exact (hn a).row (f := (l.comp V.s).comp V.p) (g := l)
    (fun z hz => V.descend l (kill_second l kill N) z hz)

end QINilpotent.PaperI.Geometry
