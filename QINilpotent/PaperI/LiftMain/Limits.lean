module

public import QINilpotent.PaperI.LiftMain.Adjust

/-! From the central cycle condition to the two scalar-tested limits in the full correction space. -/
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
variable (hS : Stationary S) {c : ℕ} (C : CentralFiltration e c) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable (strong : S.Strong) (D : Submodule ℝ (ℕ → ℝ)) (F : D →ₗ[ℝ] ℝ)
    (contains : converging ≤ D)
    (correct : ∀ (u : D) (a : ℝ), Tendsto (u : ℕ → ℝ) atTop (𝓝 a) → F u = a)
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (π : H →ₗ[ℝ] Z) (q : ℕ → L →ₗ[ℝ] Z)
    (dom : ∀ a (f : Z →ₗ[ℝ] ℝ), (fun j => f (q j a)) ∈ D)
variable (hc : Central N) (hv : Vanishes e (h.omega hS C.smooth hn V hP))

include strong hc hv in
omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z] in
theorem MC.both_limits (kill : ∀ z ∈ third N, π z = 0)
    (mark : ∀ x (f : Z →ₗ[ℝ] ℝ), Tendsto (fun j => f (π (avg ψ x) +
      π (T.s (h.correction hS C.smooth hn V T hP j x))) - f (q j x)) atTop (𝓝 0)) :
    ∃ B : ℕ → L →ₗ[ℝ] (second N).toSubmodule,
      (∀ a b (f : H →ₗ[ℝ] ℝ), Tendsto (fun j =>
        f (der (avg ψ) e a b ((second N).toSubmodule.subtype.comp (B j)))) atTop
        (𝓝 (f (avg ψ (e.ad a b) - ⁅avg ψ a,avg ψ b⁆)))) ∧
      ∀ a (f : Z →ₗ[ℝ] ℝ), Tendsto (fun j => f (π (avg ψ a + B j a)) - f (q j a))
        atTop (𝓝 0) := by
  let K := h.approx hS C.smooth hn V hP
  obtain ⟨L',hl,he⟩ := adjust (avg ψ) K hc (h.omega_third hS C.smooth hn V hP) hv
    (h.cuteq_limit hS C hn V hP strong hc)
  have hk (j : ℕ) (a : L) : K j a ∈ second N := h.approx_second hS C.smooth hn V hP j a
  let B (j : ℕ) := (K j + L' j).codRestrict (second N).toSubmodule
    (fun a => (second N).add_mem (hk j a) (third_le N (hl j a)))
  refine ⟨B,he,fun a f => (mark a f).congr' (Eventually.of_forall fun j => ?_)⟩
  change f (π (avg ψ a) + π (T.s (h.correction hS C.smooth hn V T hP j a))) - f (q j a) =
    f (π (avg ψ a + (K j a + L' j a))) - f (q j a)
  rw [← h.approx_projection hS C.smooth hn V T hP j a,T.descend π kill _ (hk j a),
    map_add π,map_add π,kill _ (hl j a),add_zero]

end QINilpotent.PaperI.Mark
