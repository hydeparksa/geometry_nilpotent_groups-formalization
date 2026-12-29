module

public import QINilpotent.PaperI.Compatible.Least

/-! A common scalar extension preserves affine identities up to errors tending to zero. -/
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
variable (F : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (correct : ∀ t a, Tendsto t atTop (𝓝 a) → F t = a)

include correct in
theorem affine_limit (c : ℝ) (u v : ℕ → ℝ)
    (e : Tendsto (fun j => (c + u j) - v j) atTop (𝓝 0)) :
    c + F u = F v := by
  have he : F (((fun _ => c) + u) - v) = 0 := correct _ _ e
  rw [map_sub,map_add,correct _ _ tendsto_const_nhds,sub_eq_zero] at he
  exact he

omit [FiniteDimensional ℝ W] in
theorem MC.Matches.limit {B : L →ₗ[ℝ] H}
    (b : h.Matches hS law hn V T hP F B) (a : L) (l : Dual ℝ H)
    (kill : ∀ z ∈ third N, l z = 0) :
    l (B a) = l (avg ψ a) + F (fun j => l (T.s (h.correction hS law hn V T hP j a))) := by
  have eq := (b a).2 (l.comp T.s)
  rw [LinearMap.comp_apply,T.descend l kill _ (b a).1,map_sub] at eq
  exact (sub_eq_iff_eq_add'.mp eq)

end QINilpotent.PaperI.Mark
