module

public import QINilpotent.PaperI.Compatible.Map

/-! The induced maps on the layers intertwine the actions and the two-brackets. -/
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
variable {I : LieIdeal ℝ H}
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (R : Piece I (second I) Y) (J : Piece (second I) (third I) Z)
variable (f : LayerMap N I ψ χ)

namespace LayerMap
omit [FiniteDimensional ℝ U] [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]

noncomputable def low : U →ₗ[ℝ] Y := (R.p.comp f.map).comp V.s
noncomputable def high : W →ₗ[ℝ] Z := (J.p.comp f.map).comp T.s

theorem action (a : L) (x : U) :
    f.low V R (V.act (avg ψ) a x) = R.act (avg χ) a (f.low V R x) := by
  change (R.p.comp f.map) (V.s _) = R.act (avg χ) a (R.p (f.map _))
  rw [R.act_proj _ _ _ (f.mem (V.mem x)),V.act_apply,
    V.descend (R.p.comp f.map) (fun _ hx => R.kill _ (f.on_second hx)) _
      (N.lie_mem (V.mem x)),LinearMap.comp_apply,f.bracket,f.average]

omit [FiniteDimensional ℝ H] [IsProbabilityMeasure μ] in
theorem pairing (x y : U) :
    f.high T J (beta V T x y) = beta R J (f.low V R x) (f.low V R y) := by
  change (J.p.comp f.map) (T.s _) = beta R J (R.p (f.map (V.s x))) (R.p (f.map (V.s y)))
  rw [beta_proj R J (f.mem (V.mem x)) (f.mem (V.mem y)),beta_apply,
    T.descend (J.p.comp f.map) (fun _ hx => J.kill _ (f.on_third hx)) _
      (LieSubmodule.lie_mem_lie (V.mem x) (V.mem y)),LinearMap.comp_apply,f.bracket]

include hn in
theorem on_eta (a : L) : push (f.low V R) (eta V.p ψ a) = eta R.p χ a := by
  have he : push f.map (fluct (ψ a)) = fluct (χ a) := by
    rw [← f.velocity,push_fluct,fluct_apply,mean_push]
  change _ = push R.p (fluct (χ a))
  rw [← he]
  exact (hn a).push_eq (f := (f.low V R).comp V.p) (g := R.p.comp f.map)
    (V.descend (R.p.comp f.map) (fun _ hx => R.kill _ (f.on_second hx)))

end LayerMap

end QINilpotent.PaperI.Mark
