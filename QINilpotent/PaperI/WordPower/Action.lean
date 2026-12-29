module

public import QINilpotent.PaperI.WordPower.Arithmetic

/-! Every row of the outer action gives a strict power gain on the whole inner group. -/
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

theorem error_length : Length (b.D C) (errorSize V f e S ψ) := by
  let D := b.D C
  have ht : ∀ g ∈ D, ∀ v, R.T g v = v :=
    fun g hg v => R.fixed_log g (h.inner_row hS law hn V ((b.mem_D C _).mp hg) v)
  have he (g : G) (hg : g ∈ D) (p : ℝ≥0∞) :
      errorSize V f e S ψ g p = size p (R.c (eta V.p ψ) S g f) := by
    rw [(h.inner_restriction hS law hn V R C b _ hg f).1]; rfl
  have l := forward_length R T₀ strong mom (h.forward hS law hn V hP R strong) ht f
  refine ⟨fun p hp ht => ?_,fun g hg p hp ht => ?_,fun g hg k hk p hp ht => ?_⟩
  · rw [he _ D.one_mem]; exact l.one p hp ht
  · rw [he _ (D.inv_mem hg),he _ hg]; exact l.inv hg p hp ht
  · rw [he _ (D.mul_mem hg hk),he _ hg,he _ hk]; exact l.mul hg hk p hp ht

theorem action_gain_on (X : L) :
    GainOn (b.D C) (errorSize V (f.comp (V.act (avg ψ) X)) e S ψ) :=
  (error_length hS law h hn V hP R strong C b T₀ _ mom).strict (C := C) (b.exp_mem C)
    fun _ hy => action_gain hS law h hn V hP R strong C b T₀ f mom X hy

end QINilpotent.PaperI.Scaling
