module

public import QINilpotent.PaperI.MotionLog.Flows
public import QINilpotent.PaperI.CommutatorPower.Theorem

/-! Restriction of a length and recovery of a strict intrinsic bound from its positive rays. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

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
variable {B : U →ₗ[ℝ] Dual ℝ U} (m : Motion T₀ (b.D C) B)
    (flows : ∀ X ∈ FirstMap.inner (avg ψ) N, m.Along e X (V.p (avg ψ X)))
    (row : ∀ g ∈ b.D C, ∀ l, m.row l g = Scalar.integral e S ((eta V.p ψ).flip l) g)
    {A A' M M' : Submodule ℝ U} {X Y : L} {a : ℝ}

omit [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L] [IsTopologicalGroup G]
    [TopologicalSpace G] in
theorem Length.restrict {D J : Subgroup G} {w : G → ℝ≥0∞ → ℝ} (l : Length D w) (le : J ≤ D) :
    Length J w where
  one := l.one
  mul _ hg _ hk := l.mul (le hg) (le hk)
  inv _ hg := l.inv (le hg)

include hS law h hn V hP R strong T₀ mom

theorem error_gain (small : ∀ X ∈ FirstMap.over (avg ψ) V A,
    Below 1 (fun t : ℝ => errorSize V f e S ψ (e.exp (t • X)))) :
    GainOn (b.DOver V C A) (errorSize V f e S ψ) := by
  have l := error_length hS law h hn V hP R strong C b T₀ f mom
  have le : b.DOver V C A ≤ b.D C := fun _ hg => hg.1
  apply (l.restrict le).strict (C := C) (C.exp_mem (b.over_closed V A))
  intro X hx
  exact l.gain (b.exp_mem C) hx.1
    (scalar_ray T₀ strong (α := (eta V.p ψ).flip f) (fun a => mom a f) X) (small X hx)

end QINilpotent.PaperI.Scaling
