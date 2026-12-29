module

public import QINilpotent.PaperI.ChoiceCentre.Section

/-! Paper I, the horizontal formula for any graph lift and its extension to the whole algebra when the third term vanishes. -/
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
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable (Λ : Dual ℝ (ℕ → ℝ))
variable (s : L →ₗ[ℝ] Chains L)
variable (hc : Central N)
include hP

include hc in
theorem graph_independent (j : ℕ) {q : Values H (Hilbert μ)}
    {r : L →ₗ[ℝ] Values H (Hilbert μ)} (hq : Within N q)
    (low : push V.p q = h.prim hS law hn V hP j)
    (hr : Derivative S e q r) (cutq : cut (P j) q = q) :
    corr (avg ψ) q r (fluct.comp ψ) = h.approx hS law hn V hP j := by
  have hp := within_map V.mem (h.prim hS law hn V hP j)
  refine independent_lift hc hp (h.lifted_der hS law hn V hP j)
    (M := P j) ?_ (lift_error V (v := fluct.comp ψ) hn) ?_ hr cutq
  · rw [MC.lifted,cut_push,h.prim_cut hS law hn V hP]
  · apply Within.lower V (hq.sub hp)
    rw [map_sub,low,lift_section,sub_self]

theorem no_third (hz : third N = ⊥) (j : ℕ) :
    (full hS law h hn V s).field (P j) = h.approx hS law hn V hP j := by
  rw [full_field hS law h hn V hP]
  apply LinearMap.ext
  intro a
  have he := read_mem (h.omega_third hS law hn V hP j) (s a)
  rw [hz,LieSubmodule.mem_bot] at he
  rw [LinearMap.sub_apply,LinearMap.comp_apply,he,sub_zero]

include hc in
theorem graph_formula (a : L) (ha : s a = 0)
    (q : ℕ → Values H (Hilbert μ)) (r : ℕ → L →ₗ[ℝ] Values H (Hilbert μ))
    (hq : ∀ j, Within N (q j)) (low : ∀ j, push V.p (q j) = h.prim hS law hn V hP j)
    (hr : ∀ j, Derivative S e (q j) (r j)) (cutq : ∀ j, cut (P j) (q j) = q j) (l : Dual ℝ H) :
    l ((full hS law h hn V s).value P Λ a) = l (avg ψ a) +
      Λ (fun j => l (corr (avg ψ) (q j) (r j) (fluct.comp ψ) a)) := by
  rw [horlift hS law h hn V hP Λ s a ha]
  simp only [fun j => graph_independent hS law h hn V hP hc j (hq j) (low j) (hr j) (cutq j)]

end QINilpotent.PaperI.Choices
