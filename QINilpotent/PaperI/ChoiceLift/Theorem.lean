module

public import QINilpotent.PaperI.ChoiceLift.Limit

/-! The full entry of the tuple is the actual Lie isomorphism for the given extension and splitting. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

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
variable (Λ : Dual ℝ (ℕ → ℝ))
variable (s : L →ₗ[ℝ] Chains L)
variable (hs : ∀ z, boundary e (s (boundary e z)) = boundary e z)
    (strong : S.Strong) (hc : Central N) (hv : Vanishes e (h.omega hS C.smooth hn V hP))
include hs strong hc hv

omit [FiniteDimensional ℝ W] in
theorem full_lift (correct : Extends Λ)
    (dims : finrank ℝ L = finrank ℝ H) (first : ∀ y : H, ∃ x, y - avg ψ x ∈ layer H 1) :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∃ B : L ≃ₗ⁅ℝ⁆ H, B.toLinearEquiv.toLinearMap = (full hS C.smooth h hn V s).value P Λ ∧
      h.Matches hS C.smooth hn V T hP Λ B.toLinearEquiv.toLinearMap := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _
  let M := (⊤ : Submodule ℝ (ℕ → ℝ))
  let d := full hS C.smooth h hn V s
  let u (j : ℕ) := (d.field (P j)).codRestrict (second N).toSubmodule
    (full_second hS C.smooth h hn V hP s j)
  let q (j : ℕ) := d.constant + d.field (P j)
  have he (a b : L) (f : Dual ℝ H) :
      Tendsto (fun j => f (correctionAt (avg ψ) (second N).toSubmodule a b (u j))) atTop
        (𝓝 (f (avg ψ ⁅a,b⁆ - ⁅avg ψ a,avg ψ b⁆))) := by
    refine (full_limit hS C h hn V hP s hs strong hc hv a b f).congr'
      (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [der_apply,sub_eq_add_neg ⁅_,_⁆,lie_skew]
    rfl
  obtain ⟨B,hb,hq⟩ := markedLift_of_limits dims (avg ψ) first (second N).toSubmodule
    (second_derived N) (fun a b => hc.commute a.property b.property)
    M (Λ.comp M.subtype) le_top (fun t a ht => correct t a ht) (LinearMap.id : H →ₗ[ℝ] H) q
    (fun _ _ => Submodule.mem_top) u he (fun a f => by
      change Tendsto (fun j => f (q j a) - f (q j a)) atTop (𝓝 0)
      simp)
  have eq : B.toLinearEquiv.toLinearMap = d.value P Λ := by
    refine LinearMap.ext fun a => (evalEquiv ℝ H).injective (LinearMap.ext fun f => ?_)
    exact (hq a f).trans (d.value_on Λ correct (f.comp (LinearMap.applyₗ a))).symm
  refine ⟨B,eq,?_⟩
  rw [eq]
  apply full_matches
  rw [← show B.toLinearEquiv.toLinearMap = (full hS C.smooth h hn V s).value P Λ from eq]
  exact hb

end QINilpotent.PaperI.Choices
