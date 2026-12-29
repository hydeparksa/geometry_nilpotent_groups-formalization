module

public import QINilpotent.PaperI.FibreCover.Path

/-! A Lipschitz map above a bilipschitz base map lifts every Lipschitz path. -/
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
variable {F : G → G} {φ : N ≃ N} (hf : LipschitzWith K F)
    (hi : LipschitzWith J φ.symm) (comm : ∀ x, π (F x) = φ (π x))

include H T h hf hi comm

theorem raise_path {f : ℝ → G} {B : ℝ≥0} (hl : LipschitzWith B f) {x : G}
    (base : F x = f 0) :
    ∃ (g : ℝ → G) (R : ℝ≥0), LipschitzWith R g ∧ g 0 = x ∧ F ∘ g = f := by
  obtain ⟨_,hπ⟩ := graded_lip H T h
  have hp := hi.comp (hπ.comp hl)
  obtain ⟨g,R,hg,ho,hq⟩ := over_lift H T h hp (x := x)
    (by simp only [Function.comp_apply,← base,comm,φ.symm_apply_apply])
  refine ⟨g,R,hg,ho,lifts_eq H (hf.comp hg) hl (by simp [ho,base]) fun t => ?_⟩
  have he : π (F (g t)) = π (f t) := by
    rw [comm,show π (g t) = φ.symm (π (f t)) from congrFun hq t,φ.apply_symm_apply]
  exact ((h.horizontal T H (F (g t))).symm.trans
    (congrArg T.horizontal.p he)).trans (h.horizontal T H (f t))

theorem cover_onto (one : F 1 = 1) : Function.Surjective F := by
  have inv (v : V) (x : G) : (x * H.horizontal.lift v ∈ range F) = (x ∈ range F) := by
    have step (y : G) (w : V) (hy : y ∈ range F) : y * H.horizontal.lift w ∈ range F := by
      obtain ⟨z,hz⟩ := hy
      obtain ⟨_,hl⟩ := path_lip H.horizontal y w
      obtain ⟨g,_,_,_,he⟩ := raise_path H T h hf hi comm hl (x := z)
        (by simp [path,Horizontal.lift,e.zero,hz])
      exact ⟨g 1,by simpa only [Function.comp_apply,path,one_smul] using congrFun he 1⟩
    apply propext
    exact ⟨fun y => by simpa [Horizontal.lift,e.neg] using step _ (-v) y,step _ _⟩
  intro x
  change x ∈ range F
  rw [H.generates.constant (f := fun z => z ∈ range F) inv x]
  exact ⟨1,one⟩

end QINilpotent.PaperI.Geometry
