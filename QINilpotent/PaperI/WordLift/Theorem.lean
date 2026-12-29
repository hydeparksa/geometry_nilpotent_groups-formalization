module

public import QINilpotent.PaperI.WordLift.Free

/-! From ordinary word tests and a bilipschitz base limit to the bilipschitz map of the extension. -/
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
variable [IsIsometricSMul N N] {I : Type*}

theorem word_limit (A J : ℝ≥0) :
    ∃ B R : ℝ≥0, ∀ {l : Filter I} [l.NeBot] {g : I → G → V} {f : G → V}
      {K : ℝ≥0} {φ : N ≃ N},
      (∀ᶠ j in l, LipschitzWith K (g j)) → (∀ x, Tendsto (fun j => g j x) l (𝓝 (f x))) →
      Q.Tests l g → LipschitzWith A φ → LipschitzWith J φ.symm → φ 1 = 1 →
      (∀ x, T.horizontal.p (φ (Q.π x)) = f x) →
      ∃ U : (G ⧸ Q.relations) ≃ (G ⧸ Q.relations), U 1 = 1 ∧
        LipschitzWith B U ∧ LipschitzWith R U.symm ∧
        ∀ x, Q.stratified.horizontal.p (U (Q.project x)) = f x := by
  obtain ⟨B,R,desc⟩ := lift_descent H Q.stratified Q.project_graded T Q.base_graded Q.separate A J
  refine ⟨B,R,?_⟩
  intro l _ g f K φ hg ht tests hφ hi one hp
  obtain ⟨F,ho,hl,comm,cubic⟩ := Q.from_words hg ht tests hφ one hp
  obtain ⟨U,eq,unit,hB,hR,over⟩ := desc F φ ho hl hφ hi comm cubic
  refine ⟨U,unit,hB,hR,fun x => ?_⟩
  exact (Q.base_graded.horizontal T Q.stratified _).symm.trans (by
    rw [over,Q.base_project,hp])

end Extension

end QINilpotent.PaperI.Geometry
