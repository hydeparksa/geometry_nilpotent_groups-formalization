module

public import QINilpotent.PaperI.Residual.Actual

/-! First assertion of the conjugation lemma, with a uniform power on the quotient. -/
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

theorem residual_fixed : residual S ψ V C b ⊤ ≤ fixedLayer (avg ψ) V := by
  rw [residual_top]
  refine le_iInf fun X u hu => LinearMap.mem_ker.mpr ?_
  apply (evalEquiv ℝ U).injective
  apply LinearMap.ext
  intro l
  change l _ = l 0
  rw [map_zero]
  exact mem_remaining.mp hu _ (action_gain_on hS law h hn V hP R strong C b T₀ l mom X)

theorem le_conj_first :
    ModGain (b.D C) (fun l => errorSize V l e S ψ) (fixedLayer (avg ψ) V) := by
  have hh := residual_fixed hS law h hn V hP R strong C b T₀ mom
  rw [residual_top] at hh
  exact (error_rows hS law h hn V R strong C b T₀ mom).least.mpr hh

theorem chain_fixed {j : ℕ} (hj : 1 ≤ j) :
    chain (residual S ψ V C b) j ≤ fixedLayer (avg ψ) V := by
  have hh := descending (residual_mono (S := S) V C b) hj
  rw [chain_succ,chain_zero] at hh
  exact hh.trans (residual_fixed hS law h hn V hP R strong C b T₀ mom)

theorem stable_fixed_layer : stable (residual S ψ V C b) ≤ fixedLayer (avg ψ) V :=
  (stable_le _ 1).trans (chain_fixed hS law h hn V hP R strong C b T₀ mom le_rfl)

end QINilpotent.PaperI.Scaling
