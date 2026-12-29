module

public import QINilpotent.PaperI.Compatible.Layers

/-! Uniqueness on a cut carries the primitive and correction along the map of layers. -/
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
variable (z : LayerMap N I ψ χ) (g : MC e S χ) (hi : Attains I χ)

theorem LayerMap.primitive (j : ℕ) :
    push (z.low V R) (h.prim hS law hn V hP j) = g.prim hS law hi R hP j := by
  let k := z.low V R
  refine Rows.unique law (hP.cut j) ?_ (g.solves hS law hi R hP j)
  intro f
  have hp := h.solves hS law hn V hP j (f.comp k)
  refine ⟨hp.1,fun a => ?_⟩
  have act : (k.comp ((h.rho hS law hn V).r a)) = ((g.rho hS law hi R).r a).comp k :=
    LinearMap.ext (z.action V R a)
  have he (p : Values U (Hilbert μ)) :
      push ((g.rho hS law hi R).r a) (push k p) f =
      push ((h.rho hS law hn V).r a) p (f.comp k) :=
    congrArg (fun u : U →ₗ[ℝ] Y => p (f.comp u)) act.symm
  have eq := hp.2 a
  rw [Rows.target_apply,Coeff.on_row] at eq
  rw [Rows.target_apply,Coeff.on_row,← z.on_eta hn V R a,he]
  exact eq

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z] in
theorem LayerMap.correction (j : ℕ) (a : L) :
    (z.high T J) (h.correction hS law hn V T hP j a) =
      g.correction hS law hi R J hP j a := by
  rw [MC.correction,K_apply,map_smul,
    natural _ (beta R J) _ _ (z.pairing V T R J),
    ← cut_push,z.on_eta hn V R,z.primitive hS law h hn V hP R g hi]
  rfl

end QINilpotent.PaperI.Mark
