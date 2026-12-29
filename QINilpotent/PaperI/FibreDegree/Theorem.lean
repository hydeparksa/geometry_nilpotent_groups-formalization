module

public import QINilpotent.PaperI.FibreDegree.Descent

/-! The descent and inversion argument of le:liftcone with uniform constants. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N] [IsIsometricSMul N N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {π : G →* N} (h : Flow.Graded d j e i π LinearMap.id)
variable {Y R : Type*} [Group Y] [MetricSpace Y] [IsTopologicalGroup Y] [IsIsometricSMul Y Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    {a : ExpChart Y R} {b : V →ₗ[ℝ] R} {D'' : Dilations Y} {n : ℕ}
    (S : Stratified a D'' b n)
    {ρ : N →* Y} (p : Flow.Graded a b d j ρ LinearMap.id)
    (sep : ∀ x, ρ x = 1 → T.truncation.w x = 0 → T.truncation.z x = 0 → x = 1)

include H T h S p sep

theorem lift_descent (A J : ℝ≥0) :
    ∃ B R' : ℝ≥0, ∀ (F : G → N) (φ : Y ≃ Y), F 1 = 1 → Along H.horizontal F →
      LipschitzWith A φ → LipschitzWith J φ.symm → (∀ x, ρ (F x) = φ (ρ (π x))) →
      (∀ y ∈ stratum e i 2, π (e.exp y) = 1 → T.truncation.z (F (e.exp y)) = 0) →
      ∃ U : N ≃ N, (∀ x, U (π x) = F x) ∧ U 1 = 1 ∧
        LipschitzWith B U ∧ LipschitzWith R' U.symm ∧ ∀ x, ρ (U x) = φ (ρ x) := by
  obtain ⟨B,R',hB⟩ := over_equiv T S p A J
  refine ⟨B,R',fun F φ one hf ha hj comm cubic => ?_⟩
  have : LocallyCompactSpace Y := a.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨C,hπ⟩ := graded_lip H T h
  obtain ⟨E,hρ⟩ := graded_lip T S p
  obtain ⟨L,hp⟩ := S.horizontal.proj_lip
  obtain ⟨_,hk⟩ := full_control H T (L * (A * (E * C)))
  have he : T.horizontal.p ∘ F = S.horizontal.p ∘ (φ ∘ (ρ ∘ π)) := by
    funext x
    simp only [Function.comp_apply,← comm]
    exact (p.horizontal S T _).symm
  have hl := hk F hf (by rw [he]; exact hp.comp (ha.comp (hρ.comp hπ)))
  obtain ⟨f,eq,along,unit,over⟩ := descend H T h S p sep hl one comm cubic
  obtain ⟨U,hu,h₁,h₂⟩ := hB f φ unit along ha hj over
  exact ⟨U,fun x => (hu _).trans (eq x),(hu _).trans unit,h₁,h₂,
    fun x => (congrArg ρ (hu x)).trans (over x)⟩

end QINilpotent.PaperI.Geometry
