module

public import QINilpotent.PaperI.ForwardConjugation.Little

/-! Strict gains on every inner ray for the rows of the ambient action. -/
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

noncomputable def errorSize (e : ExpChart G L) (S : Action G (Hilbert μ))
    (ψ : L →ₗ[ℝ] Values H (Hilbert μ)) (g : G) (p : ℝ≥0∞) :=
  size p (Scalar.integral e S ((eta V.p ψ).flip f) g)

include hS law h hn V hP R strong C b T₀ mom

theorem error_little {Y : L} (hy : Y ∈ FirstMap.inner (avg ψ) N) :
    Little (fun t p => size p (R.c (eta V.p ψ) S (e.exp (t • Y)) f)) := by
  intro p _ ht
  apply little_on_ray (a := fun g => size p (R.c (eta V.p ψ) S g f)) (fun _ => positive _ _)
    (b.exp_mem C) hy
  intro B hB
  have he (g : b.D C) : R.c (eta V.p ψ) S g.val f = innerError (S := S) V C b f g :=
    (h.inner_restriction hS law hn V R C b _ g.property f).1
  simp_rw [he]
  exact inner_little hS law h hn V hP R strong C b T₀ f
    (fun a => (mom a f).all) hB p ht

theorem action_gain (X : L) {Y : L} (hy : Y ∈ FirstMap.inner (avg ψ) N) :
    RayGain e (errorSize V (f.comp (V.act (avg ψ) X)) e S ψ) Y := by
  have hs := fun a ha l => h.inner_row hS law hn V (a := a) ha l
  have hx := (conjugation_gain R T₀ strong mom (h.forward hS law hn V hP R strong)
    C (b.exp_mem C) b.ideal hy f hs
    (fun a ha => error_little hS law h hn V hP R strong C b T₀ f mom (Y := a) ha) X).2
  rw [Coeff.row,neg_neg] at hx
  obtain ⟨a,ha,ha',K,hK,hh⟩ := hx
  refine ⟨a,ha,ha',K,hK,fun r hr t ht p hp he => ?_⟩
  have hm := (b.exp_mem C _).mpr (Submodule.smul_mem _ t hy)
  have hk := hh r hr t ht p hp he
  dsimp only at hk
  rw [(h.inner_restriction hS law hn V R C b _ hm _).1] at hk
  exact hk

end QINilpotent.PaperI.Scaling
