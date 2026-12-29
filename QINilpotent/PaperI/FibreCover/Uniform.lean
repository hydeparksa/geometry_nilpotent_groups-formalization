module

public import QINilpotent.PaperI.FibreCover.Injective

/-! Both Lipschitz constants of the lift depend only on the projection and the base bounds. -/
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

include H T h

theorem over_control (A : ℝ≥0) :
    ∃ B : ℝ≥0, ∀ (F : G → G) (φ : N → N), Along H.horizontal F →
      LipschitzWith A φ → (∀ x, π (F x) = φ (π x)) → LipschitzWith B F := by
  have : LocallyCompactSpace N := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨C,hπ⟩ := graded_lip H T h
  obtain ⟨R,hp⟩ := T.horizontal.proj_lip
  obtain ⟨B,hB⟩ := full_control H H (R * (A * C))
  refine ⟨B,fun F φ hf hl comm => hB F hf ?_⟩
  have he : H.horizontal.p ∘ F = T.horizontal.p ∘ (φ ∘ π) := by
    funext x
    simp only [Function.comp_apply,← comm]
    exact (h.horizontal T H _).symm
  rw [he]
  exact hp.comp (hl.comp hπ)

theorem over_equiv (A J : ℝ≥0) :
    ∃ B R : ℝ≥0, ∀ (F : G → G) (φ : N ≃ N), F 1 = 1 → Along H.horizontal F →
      LipschitzWith A φ → LipschitzWith J φ.symm → (∀ x, π (F x) = φ (π x)) →
      ∃ U : G ≃ G, (∀ x, U x = F x) ∧ LipschitzWith B U ∧ LipschitzWith R U.symm := by
  obtain ⟨B,hB⟩ := over_control H T h A
  obtain ⟨R,hR⟩ := over_control H T h J
  refine ⟨B,R,fun F φ one hf ha hj comm => ?_⟩
  have hl := hB F φ hf ha comm
  let U := Equiv.ofBijective F
    ⟨cover_inj H T h hl hj comm one,cover_onto H T h hl hj comm one⟩
  have hu (x : G) : F (U.symm x) = x := U.apply_symm_apply x
  refine ⟨U,fun _ => rfl,hl,hR U.symm φ.symm ?_ hj ?_⟩
  · intro x v
    obtain ⟨_,hk⟩ := path_lip H.horizontal x v
    obtain ⟨g,L,hg,_,he⟩ := raise_path H T h hl hj comm hk (x := U.symm x)
      (by simp [hu,path,Horizontal.lift,e.zero])
    have he' : U.symm ∘ path H.horizontal x v = g := by
      funext t
      exact U.injective ((U.apply_symm_apply _).trans (congrFun he t).symm)
    exact ⟨L,he'.symm ▸ hg⟩
  intro x
  apply φ.injective
  rw [φ.apply_symm_apply,← comm,hu]

end QINilpotent.PaperI.Geometry
