module

public import QINilpotent.PaperI.VariationDescent.Infinitesimal

/-! Descend both readings at once. Evaluate the second on the fixed complement of the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable {U : Substitution H}
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι) (q : L →ₗ[ℝ] Z)
    {r t : ℕ → ℝ} {l : Ultrafilter ℕ}
variable {B : V →ₗ[ℝ] V} {u : G → V}
namespace Motion
variable [IsIsometricSMul G G] {m : Motion U l B u} {w w' : List V}
variable {f q} {p : L →ₗ[ℝ] Z}
    {Y : List V → V →L[ℝ] L} {W : List V → L} (h : m.Reads Y W)
    (hl : (l : Filter ℕ) ≤ atTop) (hp : Limit U f q r t p) (test : Tests U f q l r t m.ε m.F)
include h hl hp test

theorem Reads.descend :
    ∃ (y : G → V →ₗ[ℝ] Z) (z : G → Z), ∀ w,
      (∀ a, y (wordPoint H w) a = p (Y w (clean f a))) ∧ z (wordPoint H w) = p (W w) := by
  choose word hw using words_onto H
  refine ⟨fun x => p.comp ((Y (word x)).toLinearMap.comp (clean f)),
    fun x => p (W (word x)),fun w => ⟨fun a => ?_,?_⟩⟩
  · exact h.equal_second hl hp test (hw _) _
  · exact h.equal_third hl hp test (hw _)

end Motion

end QINilpotent.PaperI.Geometry.Variation
