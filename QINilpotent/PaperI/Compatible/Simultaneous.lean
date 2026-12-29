module

public import QINilpotent.PaperI.Compatible.Matches

/-! Simultaneous compatibility for one gauge, with every larger ideal and all choices of sections. -/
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
variable {I : LieIdeal ℝ H} (le : N ≤ I)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (R : Piece I (second I) Y) (J : Piece (second I) (third I) Z)
variable (F : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (correct : ∀ t a, Tendsto t atTop (𝓝 a) → F t = a)

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]
variable {B : L →ₗ[ℝ] H}

theorem MC.Matches.transfer (z : LayerMap N I ψ χ) (g : MC e S χ) (hi : Attains I χ)
    (b : h.Matches hS law hn V T hP F B) :
    g.Matches hS law hi R J hP F (z.map.comp B) := by
  intro a
  obtain ⟨hb,eq⟩ := b a
  rw [LinearMap.comp_apply,← z.average,← map_sub]
  refine ⟨z.on_second hb, fun f => ?_⟩
  have he : z.high T J (T.p (B a - avg ψ a)) = J.p (z.map (B a - avg ψ a)) :=
    T.descend (J.p.comp z.map) (fun _ hx => J.kill _ (z.on_third hx)) _ hb
  rw [← he]
  refine (eq (f.comp (z.high T J))).trans (congrArg F (funext fun j => ?_))
  exact congrArg f (z.correction hS law h hn V T hP R J g hi j a)

include le

theorem MC.Matches.enlarge (hi : Attains I ψ)
    (b : h.Matches hS law hn V T hP F B) :
    h.Matches hS law hi R J hP F B :=
  b.transfer hS law h hn V T hP R J F (LayerMap.inclusion ψ le) h hi

theorem MC.Matches.project (b : h.Matches hS law hn V T hP F B) :
    ∃ hi : Attains I ψ, h.Matches hS law hi R J hP F B :=
  ⟨fun a => (hn a).mono le, b.enlarge hS law h hn V T hP le R J F _⟩

end QINilpotent.PaperI.Mark
