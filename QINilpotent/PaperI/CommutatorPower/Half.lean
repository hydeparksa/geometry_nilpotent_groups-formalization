module

public import QINilpotent.PaperI.CommutatorPower.Scalar

/-! The remaining scalar errors on the inverse image of the first kernel have at most square-root growth. -/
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

include hS law h hn V hP R strong T₀ mom

theorem le_conj_second {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (p : H →ₗ[ℝ] Y)
    (kill : ∀ a b : H, p ⁅a,b⁆ = 0)
    (inj : ∀ y, p (avg ψ y) = 0 → y ∈ series C 1) :
    ModPower (b.DOver V C (LinearMap.ker (p.comp V.s))) (fun f => errorSize V f e S ψ)
      (actionRange (avg ψ) V) (1/2) := by
  intro f hf
  let α := (eta V.p ψ).flip f
  have ha : ∀ a, PolyMoments μ (α a) := fun a => mom a f
  have len := scalar_length T₀ strong ha (error_additive hS law h hn V hP R strong f hf)
  apply (len _).intrinsic (C := C) (C.exp_mem (b.over_closed V _)) (by norm_num)
  intro x hx
  apply (len ⊤).ray_half C (scalar_ray T₀ strong ha)
  apply inj
  rw [← V.descend p (kill_second p kill N) _ hx.1]
  exact hx.2

end QINilpotent.PaperI.Scaling
