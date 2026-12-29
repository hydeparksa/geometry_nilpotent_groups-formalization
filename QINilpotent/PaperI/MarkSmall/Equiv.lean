module

public import QINilpotent.PaperI.MarkSmall.Compare

/-! The marked Lie isomorphism when the third intrinsic term vanishes. -/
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
variable (strong : S.Strong) (D : Submodule ℝ (ℕ → ℝ)) (F : D →ₗ[ℝ] ℝ)
    (contains : converging ≤ D)
    (correct : ∀ (u : D) (a : ℝ), Tendsto (u : ℕ → ℝ) atTop (𝓝 a) → F u = a)
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (π : H →ₗ[ℝ] Z) (q : ℕ → L →ₗ[ℝ] Z)
    (dom : ∀ a (f : Z →ₗ[ℝ] ℝ), (fun j => f (q j a)) ∈ D)

include strong contains correct in
theorem MC.small (flat : third N = ⊥) (dims : finrank ℝ L = finrank ℝ H)
    (first : ∀ y : H, ∃ x, y - avg ψ x ∈ layer H 1)
    (approx : ∀ x (f : Z →ₗ[ℝ] ℝ),
      Tendsto (fun j => f (π (avg ψ x) + π (T.s (h.correction hS law hn V T hP j x))) -
        f (q j x)) atTop (𝓝 0)) :
    let _ := ExpChart.lieRing law
    let _ := ExpChart.lieAlgebra law
    ∃ B : L ≃ₗ⁅ℝ⁆ H, (∀ a, B a - avg ψ a ∈ second N) ∧
      ∀ a (f : Z →ₗ[ℝ] ℝ), f (π (B a)) = F ⟨_,dom a f⟩ := by
  let _ := ExpChart.lieRing law
  let _ := ExpChart.lieAlgebra law
  obtain ⟨R,ha,hl⟩ := extend_limit D F contains correct
  have hz : ∀ x ∈ third N, (LieHom.id : H →ₗ⁅ℝ⁆ H) x = 0 := by
    intro x hx
    rw [flat,LieSubmodule.mem_bot] at hx
    exact hx
  obtain ⟨B,k,hb,hk⟩ := h.lift hS law hn V T hP strong ⊤
    (R.comp (⊤ : Submodule ℝ (ℕ → ℝ)).subtype) le_top (fun u a => hl u a)
    (fun _ _ => Submodule.mem_top) LieHom.id hz
  have he (x : L) : B x = avg ψ x + T.s (k x) := hb x
  have bij : Function.Bijective B := by
    apply marked_bijective B dims
    intro y
    obtain ⟨x,hx⟩ := first y
    refine ⟨x,?_⟩
    rw [he,← sub_sub]
    exact (layer H 1).sub_mem hx (second_derived N (T.mem _))
  refine ⟨LieEquiv.ofBijective B bij,fun a => ?_,fun a f => ?_⟩
  · change B a - _ ∈ _
    rw [he,add_sub_cancel_left]
    exact T.mem _
  · change f (π (B a)) = _
    rw [he,map_add,map_add,← ha]
    let m := (f.comp π).comp T.s
    have hlk : m (k a) = R (fun j => m (h.correction hS law hn V T hP j a)) := hk a m
    have hh := hl (((fun _ => f (π (avg ψ a))) +
        (fun j => m (h.correction hS law hn V T hP j a))) - (fun j => f (q j a))) 0 (by
      have hh := approx a f
      simp only [map_add] at hh
      exact hh)
    rw [map_sub,map_add,hl _ _ tendsto_const_nhds,← hlk,sub_eq_zero] at hh
    exact hh

end QINilpotent.PaperI.Mark
