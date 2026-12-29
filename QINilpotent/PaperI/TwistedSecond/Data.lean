module

public import QINilpotent.PaperI.TwistedSecond.Limit

/-! First and second equations for a normalised relative gauge. -/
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
    {ψ χ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
    (g : MC e S χ) (hi : Attains N χ)
    {u : Values U (Hilbert μ)} {z : H}

namespace Relative

structure Link (e : ExpChart G L) (S : Action G (Hilbert μ))
    (ψ χ : L →ₗ[ℝ] Values H (Hilbert μ)) (V : Piece N (second N) U)
    (T : Piece (second N) (third N) W) (u : Values U (Hilbert μ)) (z : H) : Prop where
  centred : Centred S u
  mean_mem : z ∈ second N
  diff : ∀ a, avg χ a - avg ψ a ∈ second N
  row : ∀ a f, S.HasD e a (u f) ((eta V.p χ a - eta V.p ψ a - push (V.act (avg ψ) a) u) f)
  value : ∀ a, T.p (avg χ a - avg ψ a) = T.p ⁅avg ψ a,z⁆ -
    (1/2:ℝ) • pair (beta V T) u (eta V.p ψ a + eta V.p χ a)

omit [IsTopologicalGroup G] [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] in
theorem Link.act (r : Link e S ψ χ V T u z) (a : L) : V.act (avg ψ) a = V.act (avg χ) a := by
  apply LinearMap.ext
  intro v
  have he := V.kill _ ((second N).lie_mem (x := V.s v) (r.diff a))
  rw [lie_sub,map_sub,sub_eq_zero,← lie_skew,← lie_skew (V.s v) (avg ψ a),map_neg,map_neg,
    neg_inj] at he
  exact he.symm

end Relative

end QINilpotent.PaperI.Mark
