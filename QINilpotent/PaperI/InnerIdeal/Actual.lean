module

public import QINilpotent.PaperI.InnerIdeal.Action

/-! The mean of any attaining velocity gives the requisite map once its first marking is onto. -/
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
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)


variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (p : H →ₗ[ℝ] Y)
    (ker : ∀ y, p y = 0 → y ∈ layer H 1)
    (onto : Function.Surjective (p.comp (avg ψ)))

include hS law h hn ker onto in
omit [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L] in
theorem MC.firstMap : FirstMap e (avg ψ) N := by
  refine ⟨h.in_second hS law hn,fun y => ?_⟩
  obtain ⟨a,ha⟩ := onto (p y)
  exact ⟨a,ker _ (by rw [LinearMap.comp_apply] at ha; rw [map_sub,ha,sub_self])⟩

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
theorem MC.inner_row {a : L} (ha : a ∈ FirstMap.inner (avg ψ) N) (f : Dual ℝ U) :
    (h.rho hS law hn V).rows.s a f = 0 := by
  rw [Coeff.row,neg_eq_zero]
  ext v
  exact (congrArg f (FirstMap.action_zero V ha v)).trans (map_zero f)

include hn in
theorem MC.inner_deriv {a : L} (ha : a ∈ FirstMap.inner (avg ψ) N) (f : Dual ℝ U) (j : ℕ) :
    S.HasD e a (h.prim hS law hn V hP j f) ((P j).P (eta V.p ψ a f)) := by
  have hh := (h.solves hS law hn V hP j f).2 a
  rwa [Rows.target_apply,h.inner_row hS law hn V ha,map_zero,add_zero] at hh

end QINilpotent.PaperI.Mark
