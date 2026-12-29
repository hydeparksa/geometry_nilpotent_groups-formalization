module

public import QINilpotent.PaperI.LiftMain.Limits

/-! The Lie isomorphism in §17 after the central cycle estimate. -/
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

include strong hc hv contains correct in
omit [FiniteDimensional ℝ W] in
theorem MC.after_cycles (dims : finrank ℝ L = finrank ℝ H)
    (first : ∀ y : H, ∃ x, y - avg ψ x ∈ layer H 1)
    (kill : ∀ z ∈ third N, π z = 0)
    (mark : ∀ x (f : Z →ₗ[ℝ] ℝ), Tendsto (fun j => f (π (avg ψ x) +
      π (T.s (h.correction hS C.smooth hn V T hP j x))) - f (q j x)) atTop (𝓝 0)) :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∃ B : L ≃ₗ⁅ℝ⁆ H, (∀ a, B a - avg ψ a ∈ second N) ∧
      ∀ a (f : Z →ₗ[ℝ] ℝ), f (π (B a)) = F ⟨_,dom a f⟩ := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  obtain ⟨u,he,hm⟩ := h.both_limits hS C hn V T hP strong π q hc hv kill mark
  refine markedLift_of_limits dims (avg ψ) first (second N).toSubmodule
    (second_derived N) (fun a b => hc.commute a.property b.property)
    D F contains correct π q dom u (fun a b f => ?_) hm
  refine (he a b f).congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [der_apply,sub_eq_add_neg ⁅_,_⁆,lie_skew]
  rfl

end QINilpotent.PaperI.Mark
