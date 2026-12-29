module

public import QINilpotent.PaperI.WordLift.Tests

/-! The limiting word tests produce the map before descent and kill its cubic relations. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Extension
variable {H T} (Q : Extension H T Z)
variable [IsIsometricSMul G G]

attribute [local instance] Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient
variable {I : Type*} {l : Filter I} {g : I → G → V} {f : G → V}
variable [IsIsometricSMul N N] [l.NeBot]
    (hg : ∀ᶠ j in l, LipschitzWith J (g j))
    (ht : ∀ x, Tendsto (fun j => g j x) l (𝓝 (f x))) (tests : Q.Tests l g)
    {φ : N ≃ N} (hφ : LipschitzWith K φ) (one : φ 1 = 1)
    (hp : ∀ x, T.horizontal.p (φ (Q.π x)) = f x)

include hg ht tests

include hφ one hp in
theorem from_words :
    ∃ F : G → G ⧸ Q.relations, F 1 = 1 ∧ Along H.horizontal F ∧
      (∀ x, Q.base (F x) = φ (Q.π x)) ∧
      ∀ y ∈ stratum e i 2, Q.project (e.exp y) = 1 →
        Q.stratified.truncation.z (F (e.exp y)) = 0 := by
  obtain ⟨_,hπ⟩ := graded_lip H T Q.graded
  have hf : LipschitzWith J f := LipschitzWith.of_dist_le_mul fun x y =>
    le_of_tendsto ((ht x).dist (ht y)) (hg.mono fun _ h => h.dist_le_mul x y)
  have he (w : List V) : Q.π (travel H f w) = φ (Q.π (wordPoint H w)) :=
    travel_over H T Q.graded hf (hφ.comp hπ) (by simp [one]) hp w
  have indep (w w' : List V) (eq : wordPoint H w = wordPoint H w') :
      Q.project (travel H f w) = Q.project (travel H f w') := by
    refine (Q.project_eq _ _).mpr ⟨by rw [he,he,eq],fun v => ?_,?_⟩
    · exact sub_eq_zero.mp (tendsto_nhds_unique
        ((Q.pair_limit hf hg ht w v).sub (Q.pair_limit hf hg ht w' v))
        (tests.second _ _ eq v))
    · exact sub_eq_zero.mp (tendsto_nhds_unique
        ((Q.top_limit hf hg ht w).sub (Q.top_limit hf hg ht w')) (tests.third _ _ eq))
  obtain ⟨F,hw,ho,hl⟩ := travel_map H Q.stratified Q.project_graded hf indep
  refine ⟨F,ho,hl,fun x => ?_,fun y hy hy' => ?_⟩
  · obtain ⟨w,rfl⟩ := words_onto H x
    rw [hw,Q.base_project,he]
  obtain ⟨w,hw'⟩ := words_onto H (e.exp y)
  rw [← hw',hw]
  apply Q.faithful (Q.stratified.layer_mem 2 _)
  refine (Q.read_third (travel H f w)).trans ?_
  exact tendsto_nhds_unique (Q.top_limit hf hg ht w)
    (tests.cubic _ _ hw' hy ((Q.cubic_relation hy).mp hy'))

end Extension

end QINilpotent.PaperI.Geometry
