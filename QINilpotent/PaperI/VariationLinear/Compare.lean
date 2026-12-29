module

public import QINilpotent.PaperI.VariationLinear.Naturality

/-! Replace the first displacement by its linear limit, keeping the moving model and the parameter fixed. -/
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
variable {U : Substitution H} {l : Ultrafilter ℕ} {B : V →ₗ[ℝ] V} {u : G → V}
namespace Motion
variable (m : Motion U l B u) [IsIsometricSMul G G]
variable (A : V →ₗ[ℝ] V) (hu : ∀ x, u x = A (H.horizontal.p x))

noncomputable def perturbed (n : ℕ) : V →ₗ[ℝ] V := m.A n + m.ε n • A

noncomputable def comparison (hu : ∀ x, u x = A (H.horizontal.p x)) : Motion U l B u where
  ε := m.ε
  A := m.A
  F n := m.perturbed A n ∘ H.horizontal.p
  g _ := u
  pos := m.pos
  small := m.small
  columns := m.columns
  point _ := tendsto_const_nhds
  lip n := by
    have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
    obtain ⟨_,hp⟩ := H.horizontal.proj_lip
    exact ⟨_,(m.perturbed A n).toContinuousLinearMap.lipschitzWith.comp hp⟩
  base _ := by rw [Function.comp_apply,H.horizontal.one,map_zero]
  expansion n x := by rw [hu]; rfl
  holder R := by
    obtain ⟨K,hK,hh⟩ := m.holder R
    refine ⟨K,hK,Eventually.of_forall fun _ {x y} hx hy => ?_⟩
    exact le_of_tendsto ((m.point x).dist (m.point y)) (hh.mono fun _ h => h hx hy)

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem perturbed_limit (x : V) :
    Tendsto (fun n => m.perturbed A n x) (l : Filter ℕ) (𝓝 (B x)) := by
  simpa only [zero_smul,add_zero] using!
    (m.columns x).add (m.small.smul (tendsto_const_nhds (x := A x)))

theorem comparison_travel (n : ℕ) (w : List V) :
    travel H ((m.comparison A hu).F n) w = U.act (m.perturbed A n) (wordPoint H w) :=
  travel_linear U _ _

end Motion

end QINilpotent.PaperI.Geometry.Variation
