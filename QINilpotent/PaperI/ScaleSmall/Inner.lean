module

public import QINilpotent.PaperI.ScaleSmall.Restricted

/-! The additive error on the inner subgroup has sublinear growth in its own word balls. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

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
    (T₀ : Spatial S) (f : Dual ℝ U) (mom : ∀ a, All (eta V.p ψ a f))

noncomputable def innerError (g : b.D C) := Scalar.integral e S ((eta V.p ψ).flip f) g.val

include hS law h hn V hP strong R in
theorem inner_additive :
    Additive (subgroup S (b.D C)) (innerError (S := S) V C b f) := by
  intro g k
  have hh := h.inner_additive hS law hn V hP R strong C b g.val _ k.property f
  rw [(h.inner_restriction hS law hn V R C b _ ((b.D C).mul_mem g.property k.property) f).2,
    (h.inner_restriction hS law hn V R C b _ g.property f).2,
    (h.inner_restriction hS law hn V R C b _ k.property f).2] at hh
  exact hh

include hS law h hn V hP strong R T₀ mom in
theorem inner_little {B : Set (b.D C)} (hb : IsCompact B) (p : ENNReal) (ht : p ≠ ⊤) :
    Small B (fun g => size p (innerError (S := S) V C b f g)) := by
  let m : e.matches (b.D C) (FirstMap.inner (avg ψ) N) := b.exp_mem C
  let α := ((eta V.p ψ).flip f).comp (FirstMap.inner (avg ψ) N).subtype
  have red' (a) : α a ∈ (Space.fixed (subgroup S (b.D C)) ⊤).Wᗮ := by
    rw [fixed_subgroup]
    exact ((Space.fixed S (b.D C)).W.starProjection_apply_eq_zero_iff.mp
      (h.conditional hS law hn V hP C b a.property f))
  exact eq_little (T₀.restrict _) (strong_subgroup _ strong) (α := α) (fun a => mom a.val)
    red' (restrict C m) (inner_additive hS law h hn V hP R strong C b f) hb p ht

end QINilpotent.PaperI.Scaling
